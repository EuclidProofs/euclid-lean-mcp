// Program resolution: from an on-chain program address to source code, with an explicit
// statement of how strongly that source is tied to the deployed program.
//
// The link comes from Solana verified builds: the OtterSec verify API reports, per program
// id, whether a reproducible build of a public repository matches the deployed bytes.
// This module trusts that report; it does not rebuild the program itself.

import * as fs from "node:fs";
import * as path from "node:path";
import { EUCLID_HOME, run } from "./core.js";

export const VERIFY_API = (process.env.EUCLID_VERIFY_API || "https://verify.osec.io").replace(/\/+$/, "");
const REPO_HOSTS = (process.env.EUCLID_REPO_HOSTS || "github.com,gitlab.com,bitbucket.org,codeberg.org")
  .split(",").map((h) => h.trim().toLowerCase()).filter(Boolean);

export type Provenance =
  /** Verified build with a recorded commit: this exact source matches the deployed program. */
  | "verified"
  /** Verified build, but the record names no commit: the repository's current head was cloned. */
  | "verified_unpinned"
  /** Source supplied by the user; nothing shows it matches the deployed program. */
  | "unmatched";

export interface Resolution {
  programId: string;
  cluster: "mainnet";
  provenance: Provenance;
  repo: string;
  /** Commit named by the verification record or the user, if any. */
  commit?: string;
  /** Full hash of the commit actually checked out. */
  resolvedCommit: string;
  sourcePath: string;
  onChainHash?: string;
  executableHash?: string;
  lastVerifiedAt?: string;
  isFrozen?: boolean;
  api: string;
  checkedAt: string;
}

export interface VerifyStatus {
  reachable: boolean;
  error?: string;
  isVerified: boolean;
  message?: string;
  onChainHash?: string;
  executableHash?: string;
  repo?: string;
  commit?: string;
  lastVerifiedAt?: string;
  isFrozen?: boolean;
  isClosed?: boolean;
}

// ---- address validation -------------------------------------------------------------------

const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";

/** True iff `s` is the base58 encoding of exactly 32 bytes (a Solana address). */
export function isProgramAddress(s: string): boolean {
  if (!/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(s)) return false;
  let n = 0n;
  for (const ch of s) n = n * 58n + BigInt(B58.indexOf(ch));
  let bytes = 0;
  while (n > 0n) {
    n >>= 8n;
    bytes++;
  }
  for (const ch of s) {
    if (ch !== "1") break;
    bytes++;
  }
  return bytes === 32;
}

// ---- repository and commit hygiene --------------------------------------------------------
// Repository URLs arrive from an external service or from the agent. They are data: only
// plain https URLs on known code hosts are cloned, and never with submodules.

export interface RepoRef {
  url: string;
  commit?: string;
}

const SHA = /^[0-9a-f]{7,40}$/i;

/** Normalises a repository URL, extracting a commit from `/commit/<sha>` or `/tree/<sha>`. */
export function parseRepoUrl(raw: string): RepoRef {
  let u: URL;
  try {
    u = new URL(raw.trim());
  } catch {
    throw new Error(`not a valid repository URL: ${raw}`);
  }
  if (u.protocol !== "https:") throw new Error("only https repository URLs are accepted");
  if (u.username || u.password) throw new Error("repository URLs with credentials are not accepted");
  const host = u.hostname.toLowerCase();
  if (!REPO_HOSTS.includes(host)) {
    throw new Error(`repository host ${host} is not on the allowed list (${REPO_HOSTS.join(", ")}); set EUCLID_REPO_HOSTS to change it`);
  }
  const parts = u.pathname.split("/").filter(Boolean);
  if (parts.length < 2) throw new Error(`repository URL has no owner/name: ${raw}`);
  const [owner, nameRaw, kind, ref] = parts;
  const name = nameRaw.replace(/\.git$/, "");
  if (![owner, name].every((p) => /^[A-Za-z0-9._-]+$/.test(p)) || owner.startsWith("-") || name.startsWith("-")) {
    throw new Error(`unexpected characters in repository path: ${raw}`);
  }
  const commit = (kind === "commit" || kind === "tree") && ref && SHA.test(ref) ? ref.toLowerCase() : undefined;
  return { url: `https://${host}/${owner}/${name}`, commit };
}

export function cleanCommit(c: unknown): string | undefined {
  return typeof c === "string" && SHA.test(c.trim()) ? c.trim().toLowerCase() : undefined;
}

// ---- verify API ---------------------------------------------------------------------------

export async function fetchStatus(programId: string): Promise<VerifyStatus> {
  let body: any;
  try {
    const res = await fetch(`${VERIFY_API}/status/${programId}`, {
      headers: { accept: "application/json" },
      signal: AbortSignal.timeout(20_000),
    });
    if (!res.ok) return { reachable: true, isVerified: false, message: `verify API answered HTTP ${res.status}` };
    body = await res.json();
  } catch (e) {
    return { reachable: false, isVerified: false, error: e instanceof Error ? e.message : String(e) };
  }
  const str = (v: unknown) => (typeof v === "string" && v.trim() && v !== "None" ? v.trim() : undefined);
  let repo: string | undefined;
  let commit = cleanCommit(body?.commit);
  const rawRepo = str(body?.repo_url);
  if (rawRepo) {
    try {
      const ref = parseRepoUrl(rawRepo);
      repo = ref.url;
      commit ??= ref.commit;
    } catch {
      repo = undefined; // an unusable URL is treated as "no source on record"
    }
  }
  return {
    reachable: true,
    isVerified: body?.is_verified === true,
    message: str(body?.message),
    onChainHash: str(body?.on_chain_hash),
    executableHash: str(body?.executable_hash),
    repo,
    commit,
    lastVerifiedAt: str(body?.last_verified_at),
    isFrozen: typeof body?.is_frozen === "boolean" ? body.is_frozen : undefined,
    isClosed: body?.is_closed === true,
  };
}

// ---- cloning ------------------------------------------------------------------------------

const GIT = ["-c", "protocol.file.allow=never", "-c", "protocol.ext.allow=never", "-c", "core.hooksPath=/dev/null"];

async function git(cwd: string, args: string[], timeoutMs = 600_000): Promise<string> {
  const r = await run("git", [...GIT, ...args], cwd, timeoutMs);
  if (r.missing) throw new Error("`git` was not found on PATH");
  if (r.code !== 0) throw new Error(`git ${args[0]} failed: ${(r.stderr || r.stdout).trim().slice(-600)}`);
  return r.stdout.trim();
}

/** Checks out `commit` (or the default branch head) of `url` into `dir`; returns the full hash. */
export async function cloneAt(url: string, commit: string | undefined, dir: string): Promise<string> {
  if (fs.existsSync(path.join(dir, ".git"))) {
    try {
      const head = await git(dir, ["rev-parse", "HEAD"]);
      if (!commit || head.startsWith(commit)) return head;
    } catch {
      /* fall through to a fresh clone */
    }
    fs.rmSync(dir, { recursive: true, force: true });
  }
  fs.mkdirSync(dir, { recursive: true });
  await git(dir, ["init", "-q"]);
  await git(dir, ["remote", "add", "origin", url]);
  try {
    // A full hash, or the default branch, can be fetched shallowly.
    await git(dir, ["fetch", "-q", "--depth", "1", "--no-tags", "origin", commit && commit.length === 40 ? commit : "HEAD"]);
    if (commit && commit.length !== 40) throw new Error("short hash: need history");
    await git(dir, ["checkout", "-q", "--detach", "FETCH_HEAD"]);
  } catch {
    // Short hashes and servers that refuse fetch-by-hash need the history.
    await git(dir, ["fetch", "-q", "--no-tags", "origin", "+refs/heads/*:refs/remotes/origin/*"]);
    if (!commit) throw new Error("could not fetch the repository's default branch");
    await git(dir, ["checkout", "-q", "--detach", commit]);
  }
  return git(dir, ["rev-parse", "HEAD"]);
}

// ---- resolution ---------------------------------------------------------------------------

export const sourcesDir = (programId: string) => path.join(EUCLID_HOME, "sources", programId);
const resolutionPath = (programId: string) => path.join(sourcesDir(programId), "resolution.json");

export function loadResolution(programId: string): Resolution | undefined {
  try {
    return JSON.parse(fs.readFileSync(resolutionPath(programId), "utf8"));
  } catch {
    return undefined;
  }
}

export type ResolveOutcome =
  | { ok: true; resolution: Resolution; notes: string[] }
  | { ok: false; reason: "closed" | "no_source" | "unreachable"; message: string; status: VerifyStatus };

export async function resolveProgram(
  programId: string,
  userRepo?: string,
  userCommit?: string,
): Promise<ResolveOutcome> {
  if (!isProgramAddress(programId)) throw new Error(`${programId} is not a Solana address (base58 encoding of 32 bytes)`);
  if (userCommit !== undefined && !cleanCommit(userCommit)) throw new Error("`commit` must be a 7–40 character hex commit hash");
  const userRef = userRepo ? parseRepoUrl(userRepo) : undefined;
  const status = await fetchStatus(programId);
  const previous = loadResolution(programId);
  const notes: string[] = [];

  if (status.isClosed) {
    return { ok: false, reason: "closed", status, message: "The verification service reports this program as closed: there is no deployed program to verify." };
  }

  let provenance: Provenance;
  let repo: string;
  let commit: string | undefined;

  if (status.isVerified && status.repo) {
    repo = status.repo;
    commit = status.commit;
    provenance = commit ? "verified" : "verified_unpinned";
    if (userRef && userRef.url !== repo) {
      notes.push(`Ignored the supplied repository ${userRef.url}: the verified build points at ${repo}.`);
    }
    if (!commit) {
      notes.push("The verification record names no commit. The repository's current head was cloned; it may be newer than what is deployed.");
    }
  } else if (userRef) {
    repo = userRef.url;
    commit = cleanCommit(userCommit) ?? userRef.commit;
    provenance = "unmatched";
    notes.push(
      status.reachable
        ? "No verified build is on record for this program. The supplied source is NOT shown to match the deployed program."
        : `The verification service could not be reached (${status.error}). The supplied source is treated as unmatched.`,
    );
  } else if (!status.reachable) {
    return {
      ok: false, reason: "unreachable", status,
      message: `The verification service at ${VERIFY_API} could not be reached (${status.error}). Retry, or pass \`repo\` to proceed with source that will be labelled unmatched.`,
    };
  } else {
    return {
      ok: false, reason: "no_source", status,
      message:
        "No verified build is on record for this program, so its address does not lead to source code. " +
        "If the program is open source, pass `repo` (and `commit`): the audit will run and be labelled as not matched to the deployed program. " +
        "If it is closed source, Euclid cannot verify it: the method needs source to model, and compiled bytecode alone is not enough.",
    };
  }

  const dir = path.join(sourcesDir(programId), commit ? commit.slice(0, 12) : "head");
  const resolvedCommit = await cloneAt(repo, commit, dir);
  if (previous?.onChainHash && status.onChainHash && previous.onChainHash !== status.onChainHash) {
    notes.push(`The deployed program changed since it was last resolved here (on-chain hash ${previous.onChainHash.slice(0, 12)}… → ${status.onChainHash.slice(0, 12)}…). Earlier audits of this address are stale.`);
  }
  const resolution: Resolution = {
    programId, cluster: "mainnet", provenance, repo, commit, resolvedCommit, sourcePath: dir,
    onChainHash: status.onChainHash, executableHash: status.executableHash, lastVerifiedAt: status.lastVerifiedAt,
    isFrozen: status.isFrozen, api: VERIFY_API, checkedAt: new Date().toISOString(),
  };
  fs.writeFileSync(resolutionPath(programId), JSON.stringify(resolution, null, 2) + "\n");
  return { ok: true, resolution, notes };
}

export function provenanceLine(r: Resolution): string {
  switch (r.provenance) {
    case "verified":
      return `Verified build: this source at commit \`${r.resolvedCommit.slice(0, 12)}\` matches the deployed program (per ${r.api}, last verified ${r.lastVerifiedAt ?? "date not given"}).`;
    case "verified_unpinned":
      return `Verified build without a recorded commit: the repository matches the deployed program per ${r.api}, but the audited commit \`${r.resolvedCommit.slice(0, 12)}\` is the repository head at resolution time and may be newer than what is deployed.`;
    case "unmatched":
      return "**Unmatched source:** supplied by the user. Nothing shows that it is the code of the deployed program.";
  }
}

/** Compares the pinned on-chain hash with the current one. */
export async function deploymentCheck(r: Resolution): Promise<string> {
  const now = await fetchStatus(r.programId);
  if (!now.reachable) return `could not check (${now.error})`;
  if (now.isClosed) return "**the program has been closed**";
  if (!r.onChainHash || !now.onChainHash) return "no on-chain hash on record to compare";
  return now.onChainHash === r.onChainHash
    ? `unchanged since resolution (on-chain hash \`${r.onChainHash.slice(0, 16)}…\`)`
    : `**CHANGED since resolution** (\`${r.onChainHash.slice(0, 12)}…\` → \`${now.onChainHash.slice(0, 12)}…\`): this certificate no longer describes the deployed program`;
}
