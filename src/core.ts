import { spawn } from "node:child_process";
import { createHash, randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { CATALOG, CatalogEntry, SANITY_FOR, byId } from "./catalog.js";
import { provenanceLine, type Resolution } from "./resolve.js";

// ---------------------------------------------------------------------------------------
// Locations
// ---------------------------------------------------------------------------------------

const HERE = path.dirname(fileURLToPath(import.meta.url));
export const PKG_ROOT = path.resolve(HERE, "..");
export const LEAN_DIR = path.join(PKG_ROOT, "lean");
export const GUIDE_PATH = path.join(PKG_ROOT, "guide", "GUIDE.md");
export const OBLIGATIONS_PATH = path.join(LEAN_DIR, "euclid-obligations", "Euclid", "Obligations.lean");
export const EUCLID_HOME = process.env.EUCLID_HOME || path.join(os.homedir(), "euclid-audits");
export const VERSION = "0.2.1";
/** Commit of EuclidProofs/Flash-Loans-Lean vendored under lean/solana-flash-guard. */
export const LIBRARY_COMMIT = "244ada1";
export const PERMITTED_AXIOMS = ["propext", "Quot.sound", "Classical.choice"];

// ---------------------------------------------------------------------------------------
// Process helpers
// ---------------------------------------------------------------------------------------

export interface RunResult {
  code: number | null;
  stdout: string;
  stderr: string;
  timedOut: boolean;
  missing: boolean;
}

function toolEnv(): NodeJS.ProcessEnv {
  const elan = path.join(os.homedir(), ".elan", "bin");
  return { ...process.env, PATH: `${elan}${path.delimiter}${process.env.PATH ?? ""}` };
}

export function run(cmd: string, args: string[], cwd: string, timeoutMs = 180_000): Promise<RunResult> {
  return new Promise((resolve) => {
    let stdout = "";
    let stderr = "";
    let timedOut = false;
    let settled = false;
    const detached = process.platform !== "win32";
    const child = spawn(cmd, args, { cwd, env: toolEnv(), stdio: ["ignore", "pipe", "pipe"], detached });
    const done = (r: RunResult) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      resolve(r);
    };
    const timer = setTimeout(() => {
      timedOut = true;
      if (detached && child.pid) {
        try {
          process.kill(-child.pid, "SIGKILL");
        } catch {
          child.kill("SIGKILL");
        }
      } else {
        child.kill("SIGKILL");
      }
    }, timeoutMs);
    child.stdout.on("data", (d) => (stdout += d));
    child.stderr.on("data", (d) => (stderr += d));
    child.on("error", (e: NodeJS.ErrnoException) => {
      done({ code: null, stdout, stderr: stderr + String(e), timedOut, missing: e.code === "ENOENT" });
    });
    child.on("close", (code) => {
      done({ code, stdout, stderr, timedOut, missing: false });
    });
  });
}

// One Lean/Lake process at a time: lake takes a build lock per workspace anyway.
let queue: Promise<unknown> = Promise.resolve();
export function serial<T>(fn: () => Promise<T>): Promise<T> {
  const next = queue.then(fn, fn);
  queue = next.catch(() => undefined);
  return next;
}

export const LAKE_MISSING =
  "`lake` was not found. Install Lean 4 with elan (https://lean-lang.org/install/), then retry. " +
  "The workspace pins its own toolchain in `lean-toolchain`; elan downloads it on first use. " +
  "Run the `doctor` tool for a full check of this machine.";

// ---------------------------------------------------------------------------------------
// Lean text of the catalog statements, read from Obligations.lean so docs cannot drift
// ---------------------------------------------------------------------------------------

let obligationsSrc: string | undefined;
function obligations(): string {
  const src = obligationsSrc ?? fs.readFileSync(OBLIGATIONS_PATH, "utf8");
  obligationsSrc = src;
  return src;
}

let cachedObligationsVersion: string | undefined;
export function obligationsVersion(): string {
  if (cachedObligationsVersion) return cachedObligationsVersion;
  try {
    const lakefile = fs.readFileSync(path.join(LEAN_DIR, "euclid-obligations", "lakefile.toml"), "utf8");
    const m = /^version\s*=\s*"([^"]+)"/m.exec(lakefile);
    cachedObligationsVersion = m?.[1] ?? VERSION;
  } catch {
    cachedObligationsVersion = VERSION;
  }
  return cachedObligationsVersion;
}

/** Returns the source block of `def <name> …` up to the next blank line. */
export function leanDef(name: string): string {
  const lines = obligations().split("\n");
  const defRe = new RegExp(`^def ${name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}(?:\\s|$)`);
  const start = lines.findIndex((l) => defRe.test(l));
  if (start < 0) return `-- definition ${name} not found`;
  let begin = start;
  // include a preceding docstring
  if (lines[start - 1]?.trimEnd().endsWith("-/")) {
    let p = start - 1;
    while (p > 0 && !lines[p].startsWith("/--") && lines[p].trim() !== "") p--;
    if (lines[p].startsWith("/--")) begin = p;
  }
  let end = start;
  while (end + 1 < lines.length && lines[end + 1].trim() !== "") end++;
  return lines.slice(begin, end + 1).join("\n");
}

// ---------------------------------------------------------------------------------------
// Lint — a first line of defence. The real judge is the kernel replay in `certify`.
// ---------------------------------------------------------------------------------------

export interface LintHit {
  file: string;
  line: number;
  rule: string;
  unfinished?: boolean;
}

/** Blank out comments, character literals, and string literals, keeping line structure. */
export function stripLean(src: string): string {
  let out = "";
  let i = 0;
  let depth = 0;
  while (i < src.length) {
    const two = src.slice(i, i + 2);
    if (depth > 0) {
      if (two === "/-") {
        depth++;
        out += "  ";
        i += 2;
      } else if (two === "-/") {
        depth--;
        out += "  ";
        i += 2;
      } else {
        out += src[i] === "\n" ? "\n" : " ";
        i++;
      }
    } else if (two === "/-") {
      depth = 1;
      out += "  ";
      i += 2;
    } else if (two === "--") {
      while (i < src.length && src[i] !== "\n") {
        out += " ";
        i++;
      }
    } else if (src[i] === "'" && (i === 0 || !/[A-Za-z0-9_']/.test(src[i - 1]))) {
      const rest = src.slice(i);
      const charLit = /^'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^'\n\\]|['\\])|[^'\\\n])'/.exec(rest);
      if (charLit) {
        out += " ".repeat(charLit[0].length);
        i += charLit[0].length;
      } else {
        out += src[i];
        i++;
      }
    } else if (src[i] === '"') {
      out += " ";
      i++;
      while (i < src.length && src[i] !== '"') {
        if (src[i] === "\\") {
          out += " ";
          i++;
        }
        out += src[i] === "\n" ? "\n" : " ";
        i++;
      }
      if (i < src.length) {
        out += " ";
        i++;
      }
    } else {
      out += src[i];
      i++;
    }
  }
  return out;
}

const UNFINISHED_TOKENS = new Set(["sorry", "admit"]);
const FORBIDDEN_TOKENS = [
  "sorry", "admit", "axiom", "native_decide", "unsafe", "opaque", "implemented_by", "extern", "csimp",
  "macro", "macro_rules", "syntax", "notation", "infix", "infixl", "infixr", "prefix", "postfix",
  "elab", "elab_rules", "declare_syntax_cat", "binder_predicate", "unif_hint",
  "initialize", "builtin_initialize", "run_cmd", "run_elab", "run_meta", "EuclidCert",
];
const TOKEN_RE = new RegExp(`(?<![\\w.'])(${FORBIDDEN_TOKENS.join("|")})(?![\\w'])`, "g");
const ALLOWED_OPTIONS = /^(maxHeartbeats|maxRecDepth|linter\.[\w.]+)$/;
const RESERVED_NS = "(?:Euclid|EuclidCert|SolanaFlashGuard)";

export function lintSource(file: string, src: string, role: "model" | "proofs"): LintHit[] {
  const hits: LintHit[] = [];
  const text = stripLean(src);
  const lineOf = (idx: number) => text.slice(0, idx).split("\n").length;
  const add = (idx: number, rule: string, unfinished = false) =>
    hits.push(unfinished ? { file, line: lineOf(idx), rule, unfinished } : { file, line: lineOf(idx), rule });

  for (const m of text.matchAll(TOKEN_RE)) {
    // `| initialize (…)` is a constructor named after the usual Anchor instruction, not the command.
    if (m[1] === "initialize" && /\|\s*$/.test(text.slice(0, m.index!))) continue;
    add(m.index!, `forbidden token \`${m[1]}\``, UNFINISHED_TOKENS.has(m[1]));
  }
  for (const m of text.matchAll(/#eval|#exit|\bdeclare_\w+/g)) add(m.index!, `forbidden command \`${m[0]}\``);
  for (const m of text.matchAll(/\bset_option\s+([\w.]+)/g)) {
    if (!ALLOWED_OPTIONS.test(m[1])) add(m.index!, `set_option ${m[1]} is not allowed`);
  }
  const allowedImport = role === "model" ? /^(SolanaFlashGuard|Euclid|Model)(\.|$)/ : /^(SolanaFlashGuard|Euclid|Model|Proofs)(\.|$)/;
  for (const m of text.matchAll(/\bimport\s+(?:all\s+)?([^\s]+)/g)) {
    if (!allowedImport.test(m[1])) add(m.index!, `import ${m[1]} is not allowed in ${role} files`);
  }
  for (const m of text.matchAll(new RegExp(`\\bnamespace\\s+(?:_root_\\.)?${RESERVED_NS}(?![\\w'])`, "g"))) {
    add(m.index!, "declaring inside a reserved namespace");
  }
  for (const m of text.matchAll(
    new RegExp(`\\b(?:theorem|lemma|def|abbrev|instance|structure|inductive|class)\\s+(?:_root_\\.)?${RESERVED_NS}\\.`, "g"),
  )) {
    add(m.index!, "declaring a name inside a reserved namespace");
  }
  return hits;
}

// ---------------------------------------------------------------------------------------
// Diagnostics parsing
// ---------------------------------------------------------------------------------------

export interface Diagnostic {
  file: string;
  line: number;
  column: number;
  severity: string;
  message: string;
}

function clip(s: string, n = 3000): string {
  return s.length > n ? s.slice(0, n) + `\n… (${s.length - n} more characters)` : s;
}

function clipTail(s: string, n = 2500): string {
  return s.length > n ? `… (${s.length - n} earlier characters)\n` + s.slice(-n) : s;
}

export function parseDiagnostics(output: string, root: string): Diagnostic[] {
  const diags: Diagnostic[] = [];
  const lines = output.split("\n");
  let pending: Diagnostic | undefined;
  const relFile = (f: unknown): string => {
    if (typeof f !== "string" || !f.trim()) return "";
    const abs = path.isAbsolute(f) ? f : path.resolve(root, f);
    return path.relative(root, abs);
  };
  const flush = () => {
    if (pending) diags.push({ ...pending, message: clip(pending.message.trimEnd()) });
    pending = undefined;
  };
  for (const line of lines) {
    if (line.startsWith("{")) {
      try {
        const j = JSON.parse(line);
        if (j && typeof j.data === "string" && j.pos) {
          flush();
          diags.push({
            file: relFile(j.fileName),
            line: j.pos.line,
            column: j.pos.column,
            severity: j.severity,
            message: clip(j.data),
          });
          continue;
        }
      } catch {
        /* fall through to text handling */
      }
    }
    const m = /^(error|warning|info): (.+?):(\d+):(\d+): (.*)$/.exec(line);
    if (m) {
      flush();
      pending = { file: relFile(m[2]), line: Number(m[3]), column: Number(m[4]), severity: m[1], message: m[5] };
    } else if (/^(error|warning|info|trace): |^[✔✖⚠ℹ] |^Some required targets|^Build completed/.test(line)) {
      flush();
      if (/^error: (?!build failed)/.test(line)) {
        diags.push({ file: "", line: 0, column: 0, severity: "error", message: line.slice(7) });
      }
    } else if (pending) {
      pending.message += "\n" + line;
    }
  }
  flush();
  return diags;
}

// ---------------------------------------------------------------------------------------
// Workspace
// ---------------------------------------------------------------------------------------

export type Verdict = "proved" | "disproved" | "open" | "not_applicable";

export interface Result {
  id: string;
  label: string;
  verdict: Verdict;
  bindings: Record<string, string>;
  proof?: string;
  statement?: string;
  axioms?: string[];
  reason?: string;
  sourcesHash: string;
  checkedAt: string;
  certified?: { at: string; sandboxed: boolean; paranoid: boolean; sourcesHash: string };
}

export interface Mapping {
  lean: string;
  source: string;
  lines?: string;
  kind: "definition" | "assumption" | "omission";
  note?: string;
}

export interface WsState {
  euclid: string;
  name: string;
  createdAt: string;
  target: { path?: string; repo?: string; commit?: string; programId?: string; notes?: string; provenance?: Resolution };
  mappings: Mapping[];
  results: Record<string, Result>;
  lastCertify?: {
    at: string;
    judgement: string;
    sandboxed: boolean;
    paranoid: boolean;
    sourcesHash: string;
    theorems: string[];
    lean: string;
  };
}

const IDENT = /^[A-Za-z_][A-Za-z0-9_'!?]*(\.[A-Za-z_][A-Za-z0-9_'!?]*)*$/;
const LABEL = /^[a-z][a-z0-9_]{0,31}$/;

export function resultKey(id: string, label: string): string {
  return label ? `${id}#${label}` : id;
}
export function certName(id: string, label: string, verdict: Verdict): string {
  const base = id.replace("-", "_") + (label ? `__${label}` : "");
  return `EuclidCert.${base}${verdict === "disproved" ? "_refuted" : ""}`;
}

function copyDir(src: string, dst: string, skip: (rel: string) => boolean, rel = ""): void {
  fs.mkdirSync(dst, { recursive: true });
  for (const ent of fs.readdirSync(src, { withFileTypes: true })) {
    const r = path.join(rel, ent.name);
    if (skip(r)) continue;
    const s = path.join(src, ent.name);
    const d = path.join(dst, ent.name);
    if (ent.isDirectory()) copyDir(s, d, skip, r);
    else if (ent.isFile()) fs.copyFileSync(s, d);
  }
}
const skipBuild = (rel: string) => rel.split(path.sep).some((p) => p === ".lake" || p === "node_modules" || p === ".git");

export class Workspace {
  constructor(public readonly root: string) {}

  get statePath(): string {
    return path.join(this.root, "euclid.json");
  }
  exists(): boolean {
    return fs.existsSync(this.statePath);
  }
  load(): WsState {
    return JSON.parse(fs.readFileSync(this.statePath, "utf8"));
  }
  save(s: WsState): void {
    fs.writeFileSync(this.statePath, JSON.stringify(s, null, 2) + "\n");
  }
  update(fn: (s: WsState) => void): WsState {
    const s = this.load();
    fn(s);
    this.save(s);
    return s;
  }

  /** Agent-owned Lean sources, relative paths, sorted. */
  sources(): string[] {
    const out: string[] = [];
    const walk = (rel: string) => {
      const abs = path.join(this.root, rel);
      if (!fs.existsSync(abs)) return;
      for (const ent of fs.readdirSync(abs, { withFileTypes: true })) {
        const r = path.join(rel, ent.name);
        if (ent.isDirectory()) walk(r);
        else if (ent.name.endsWith(".lean")) out.push(r);
      }
    };
    for (const top of ["Model", "Proofs"]) {
      if (fs.existsSync(path.join(this.root, `${top}.lean`))) out.push(`${top}.lean`);
      walk(top);
    }
    return out.sort();
  }

  roleOf(rel: string): "model" | "proofs" | undefined {
    const norm = rel.split(path.sep).join("/");
    if (norm === "Model.lean" || norm.startsWith("Model/")) return "model";
    if (norm === "Proofs.lean" || norm.startsWith("Proofs/")) return "proofs";
    return undefined;
  }

  sourcesHash(): string {
    const h = createHash("sha256");
    for (const rel of this.sources()) {
      h.update(rel + "\0");
      h.update(fs.readFileSync(path.join(this.root, rel)));
      h.update("\0");
    }
    return h.digest("hex");
  }

  lint(): LintHit[] {
    const hits: LintHit[] = [];
    for (const rel of this.sources()) {
      hits.push(...lintSource(rel, fs.readFileSync(path.join(this.root, rel), "utf8"), this.roleOf(rel)!));
    }
    return hits;
  }

  /** Resolve an agent-supplied relative path to a writable source file, or throw. */
  sourcePath(rel: string): string {
    const norm = path.normalize(rel);
    if (path.isAbsolute(norm) || norm.startsWith("..")) throw new Error("path must be relative to the workspace");
    if (!norm.endsWith(".lean") || !this.roleOf(norm)) {
      throw new Error("only Model.lean, Model/*.lean, Proofs.lean and Proofs/*.lean are writable");
    }
    return path.join(this.root, norm);
  }
}

// ---------------------------------------------------------------------------------------
// Workspace creation
// ---------------------------------------------------------------------------------------

const MODEL_SKELETON = `import SolanaFlashGuard

/-!
# Model

Definitions only. One definition per expression of the program source; record each with
the \`map_code\` tool. Split into \`Model/*.lean\` and import them here when this grows.
-/

open SolanaFlashGuard.Core

namespace Model

end Model
`;

const PROOFS_SKELETON = `import Model
import Euclid.Obligations

/-!
# Proofs

One theorem per catalog verdict. State each against the schema from
\`Euclid.Obligations\` (or its \`.Refuted\` form), then pass its name to \`submit\`.
Split into \`Proofs/*.lean\` and import them here when this grows.
-/

open SolanaFlashGuard.Core Euclid.Obligations

namespace Proofs

end Proofs
`;

const LAKEFILE = (name: string) => `name = "${name}"
defaultTargets = ["Model", "Proofs"]

[[require]]
name = "euclid-obligations"
path = "deps/euclid-obligations"

[[lean_lib]]
name = "Model"

[[lean_lib]]
name = "Proofs"

[[lean_lib]]
name = "Challenge"

[[lean_lib]]
name = "Solution"
`;

const CI_WORKFLOW = `# Re-judges this audit from a clean checkout, inside lake comparator's sandbox.
name: Euclid certify
on: [push, pull_request]
jobs:
  comparator:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - name: Install elan
        run: |
          curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
          echo "$HOME/.elan/bin" >> $GITHUB_PATH
      - name: Install bubblewrap (sandbox used by lake comparator)
        run: |
          sudo apt-get update && sudo apt-get install -y bubblewrap
          # Ubuntu 24.04 runners restrict unprivileged user namespaces by default.
          sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0 || true
      - name: Judge Solution against Challenge
        run: lake comparator
`;

export async function initWorkspace(
  root: string,
  name: string,
  target: WsState["target"],
): Promise<{ ws: Workspace; build: RunResult }> {
  if (fs.existsSync(path.join(root, "euclid.json"))) throw new Error(`a Euclid workspace already exists at ${root}`);
  const existedBefore = fs.existsSync(root);
  if (existedBefore) {
    if (!fs.statSync(root).isDirectory()) throw new Error(`${root} exists and is not a directory`);
    if (fs.readdirSync(root).length > 0) throw new Error(`${root} exists and is not empty`);
  }
  fs.mkdirSync(root, { recursive: true });
  try {
    copyDir(LEAN_DIR, path.join(root, "deps"), skipBuild);
    fs.copyFileSync(path.join(LEAN_DIR, "euclid-obligations", "lean-toolchain"), path.join(root, "lean-toolchain"));
    fs.writeFileSync(path.join(root, "lakefile.toml"), LAKEFILE(`audit-${name}`));
    fs.writeFileSync(path.join(root, "Model.lean"), MODEL_SKELETON);
    fs.writeFileSync(path.join(root, "Proofs.lean"), PROOFS_SKELETON);
    fs.writeFileSync(path.join(root, ".gitignore"), ".lake/\nEuclidTmp_*.lean\n");
    fs.mkdirSync(path.join(root, ".github", "workflows"), { recursive: true });
    fs.writeFileSync(path.join(root, ".github", "workflows", "euclid-certify.yml"), CI_WORKFLOW);
    const ws = new Workspace(root);
    ws.save({ euclid: VERSION, name, createdAt: new Date().toISOString(), target, mappings: [], results: {} });
    // Build the library once so later checks take seconds; this also writes lake-manifest.json.
    const build = await serial(() => run("lake", ["build", "Euclid", "Model", "Proofs"], root, 600_000));
    if (build.missing || build.timedOut || build.code !== 0) {
      if (!existedBefore) fs.rmSync(root, { recursive: true, force: true });
      else for (const ent of fs.readdirSync(root)) fs.rmSync(path.join(root, ent), { recursive: true, force: true });
    }
    return { ws, build };
  } catch (e) {
    if (!existedBefore) fs.rmSync(root, { recursive: true, force: true });
    else for (const ent of fs.readdirSync(root)) fs.rmSync(path.join(root, ent), { recursive: true, force: true });
    throw e;
  }
}

// ---------------------------------------------------------------------------------------
// Checking
// ---------------------------------------------------------------------------------------

export async function checkFile(ws: Workspace, rel: string): Promise<{ ok: boolean; diagnostics: Diagnostic[]; note?: string }> {
  const r = await serial(() => run("lake", ["lean", rel, "--", "--json"], ws.root));
  if (r.missing) return { ok: false, diagnostics: [], note: LAKE_MISSING };
  if (r.timedOut) return { ok: false, diagnostics: [], note: "timed out after 180 s (a tactic is probably looping; split the proof)" };
  const diagnostics = parseDiagnostics(r.stdout + "\n" + r.stderr, ws.root);
  const errors = diagnostics.filter((d) => d.severity === "error");
  const ok = r.code === 0 && errors.length === 0;
  const note = !ok && errors.length === 0 ? clip(r.stdout + r.stderr, 2000) : undefined;
  return { ok, diagnostics, note };
}

// ---------------------------------------------------------------------------------------
// Statements
// ---------------------------------------------------------------------------------------

const stripRoot = (s: string) => s.replace(/^_root_\./, "");

export function buildStatement(entry: CatalogEntry, bindings: Record<string, string>, refuted: boolean): string {
  const args: string[] = [];
  for (const p of entry.params) {
    const v = bindings[p.name];
    if (v === undefined) throw new Error(`missing binding for \`${p.name}\` (${p.type}): ${p.doc}`);
    const raw = stripRoot(v);
    if (p.kind === "nat" && /^\d+$/.test(v)) args.push(v);
    else if (IDENT.test(raw)) args.push(`_root_.${raw}`);
    else throw new Error(`binding \`${p.name}\` must be a plain Lean identifier${p.kind === "nat" ? " or a number" : ""}, got: ${v}`);
  }
  const extra = Object.keys(bindings).filter((k) => !entry.params.some((p) => p.name === k));
  if (extra.length) throw new Error(`unknown binding(s): ${extra.join(", ")}. Expected: ${entry.params.map((p) => p.name).join(", ")}`);
  return `_root_.Euclid.Obligations.${entry.lean}${refuted ? ".Refuted" : ""} ${args.join(" ")}`;
}

export interface SubmitInput {
  id: string;
  verdict: Verdict;
  label?: string;
  bindings?: Record<string, string>;
  proof?: string;
  reason?: string;
}

export interface SubmitOutcome {
  accepted: boolean;
  key: string;
  message: string;
  statement?: string;
  axioms?: string[];
  diagnostics?: Diagnostic[];
  lint?: LintHit[];
}

async function leanOnTemp(ws: Workspace, body: string): Promise<{ r: RunResult; diags: Diagnostic[]; file: string }> {
  const file = `EuclidTmp_${randomBytes(6).toString("hex")}.lean`;
  const abs = path.join(ws.root, file);
  fs.writeFileSync(abs, body);
  try {
    const r = await serial(() => run("lake", ["lean", file, "--", "--json"], ws.root));
    return { r, diags: parseDiagnostics(r.stdout + "\n" + r.stderr, ws.root), file };
  } finally {
    fs.rmSync(abs, { force: true });
  }
}

export async function submit(ws: Workspace, input: SubmitInput): Promise<SubmitOutcome> {
  const entry = byId.get(input.id);
  if (!entry) throw new Error(`unknown theorem id ${input.id}. Call \`catalog\` for the list.`);
  const label = input.label ?? "";
  if (label && !LABEL.test(label)) throw new Error("label must match [a-z][a-z0-9_]* (max 32 chars)");
  const key = resultKey(entry.id, label);
  const now = new Date().toISOString();

  if (input.verdict === "open" || input.verdict === "not_applicable") {
    if (!input.reason || input.reason.trim().length < 10) throw new Error("a `reason` (one or two sentences) is required for open / not_applicable");
    const hash = ws.sourcesHash();
    ws.update((state) => {
      state.results[key] = {
        id: entry.id, label, verdict: input.verdict, bindings: input.bindings ?? {}, reason: input.reason!.trim(),
        sourcesHash: hash, checkedAt: now,
      };
    });
    return { accepted: true, key, message: `${key} recorded as ${input.verdict.toUpperCase()} (unverified; reason stored).` };
  }

  const proofName = input.proof ? stripRoot(input.proof) : undefined;
  if (!proofName || !IDENT.test(proofName)) throw new Error("`proof` must be the fully qualified name of your theorem, e.g. Proofs.fee_bounded");
  const refuted = input.verdict === "disproved";
  const statement = buildStatement(entry, input.bindings ?? {}, refuted);
  const name = certName(entry.id, label, input.verdict);

  const lint = ws.lint();
  if (lint.length) {
    return { accepted: false, key, statement, lint, message: "Rejected by lint before Lean ran. Remove the listed constructs (guide section 5)." };
  }

  const hashBefore = ws.sourcesHash();

  // 1. The statement must elaborate against the model alone (bindings may not point into Proofs).
  const stmtCheck = await leanOnTemp(ws, `import Euclid.Obligations\nimport Model\nexample : Prop := ${statement}\n`);
  if (stmtCheck.r.missing) return { accepted: false, key, message: LAKE_MISSING };
  if (stmtCheck.r.timedOut) return { accepted: false, key, statement, message: "Lean timed out while checking the statement." };
  const stmtErrors = stmtCheck.diags.filter((d) => d.severity === "error");
  if (stmtCheck.r.code !== 0 || stmtErrors.length) {
    return {
      accepted: false, key, statement, diagnostics: stmtErrors,
      message:
        "The statement does not type-check against Model. Check that each binding is defined in Model*.lean with the type the catalog asks for" +
        (entry.instance ? `, and that \`instance : ${entry.instance} State Action\` is declared in Model (or its imports).` : "."),
    };
  }

  // 2. The proof must have exactly that type, and use only the permitted axioms.
  const body =
    `import Euclid.Obligations\nimport Model\nimport Proofs\n` +
    `theorem ${name} : ${statement} := _root_.${proofName}\n#print axioms ${name}\n`;
  const proofCheck = await leanOnTemp(ws, body);
  const errors = proofCheck.diags.filter((d) => d.severity === "error");
  if (proofCheck.r.timedOut) return { accepted: false, key, statement, message: "Lean timed out while checking the proof." };
  if (proofCheck.r.code !== 0 || errors.length) {
    return {
      accepted: false, key, statement, diagnostics: errors.slice(0, 12),
      message: "Lean rejected the proof. If the error is a type mismatch, your theorem does not state the catalog property with these bindings.",
    };
  }
  const axMsg = proofCheck.diags.find(
    (d) =>
      d.severity === "information" &&
      d.message.includes(`'${name}'`) &&
      (d.message.includes("does not depend on any axioms") || d.message.includes("depends on axioms:")),
  );
  let axioms: string[] | undefined;
  if (axMsg?.message.includes("does not depend on any axioms")) axioms = [];
  else {
    const m = /depends on axioms: \[([^\]]*)\]/.exec(axMsg?.message ?? "");
    if (m) axioms = m[1].split(",").map((s) => s.trim()).filter(Boolean);
  }
  if (!axioms) return { accepted: false, key, statement, message: "Could not read the axiom report from Lean; not recording a verdict." };
  const bad = axioms.filter((a) => !PERMITTED_AXIOMS.includes(a));
  if (bad.length) {
    return { accepted: false, key, statement, axioms, message: `Rejected: the proof depends on non-permitted axioms: ${bad.join(", ")}.` };
  }

  if (ws.sourcesHash() !== hashBefore) {
    return {
      accepted: false, key, statement,
      message: "Workspace sources changed while Lean was checking this submission; please re-submit.",
    };
  }

  let sanity: string[] = [];
  ws.update((state) => {
    state.results[key] = {
      id: entry.id, label, verdict: input.verdict, bindings: input.bindings ?? {}, proof: proofName, statement, axioms,
      sourcesHash: hashBefore, checkedAt: now,
    };
    sanity = (SANITY_FOR[entry.id] ?? []).filter((s) => state.results[resultKey(s, label)]?.verdict !== "proved");
  });
  return {
    accepted: true, key, statement, axioms,
    message:
      `${key} ${input.verdict.toUpperCase()} — accepted by Lean locally (axioms: ${axioms.length ? axioms.join(", ") : "none"}). ` +
      "Run `certify` for the clean-build kernel replay before reporting." +
      (input.verdict === "proved" && sanity.length
        ? ` To show this is not vacuous, also submit ${sanity.join(", ")}${label ? ` with label "${label}"` : ""}.`
        : ""),
  };
}

// ---------------------------------------------------------------------------------------
// Certify: clean copy + lake comparator
// ---------------------------------------------------------------------------------------

export interface CertifyOutcome {
  accepted: boolean;
  message: string;
  sandboxed?: boolean;
  theorems?: string[];
  steps?: Record<string, string>;
  detail?: string;
}

async function haveBwrap(): Promise<boolean> {
  const bin = process.env.COMPARATOR_BWRAP || "bwrap";
  const r = await run(bin, ["--version"], os.tmpdir(), 10_000);
  return r.code === 0;
}

function parseComparatorJson(stdout: string): any | undefined {
  const trimmed = stdout.trim();
  if (!trimmed) return undefined;
  try {
    const j = JSON.parse(trimmed);
    if (j && typeof j === "object" && typeof j.judgement === "string") return j;
  } catch {
    /* scan below */
  }
  const end = stdout.lastIndexOf("}");
  if (end < 0) return undefined;
  for (let idx = stdout.lastIndexOf("{", end); idx >= 0; idx = stdout.lastIndexOf("{", idx - 1)) {
    try {
      const j = JSON.parse(stdout.slice(idx, end + 1));
      if (j && typeof j === "object" && typeof j.judgement === "string") return j;
    } catch {
      /* keep scanning earlier `{` */
    }
  }
  return undefined;
}

export function writeChallenge(ws: Workspace, state: WsState): string[] {
  const resolved = Object.values(state.results)
    .filter((r) => r.verdict === "proved" || r.verdict === "disproved")
    .sort((a, b) => resultKey(a.id, a.label).localeCompare(resultKey(b.id, b.label)));
  const header = "-- Generated by euclid-lean-mcp. Do not edit: regenerate with the `certify` tool.\n";
  let challenge = header + "import Euclid.Obligations\nimport Model\n\n";
  let solution = header + "import Euclid.Obligations\nimport Model\nimport Proofs\n\n";
  const names: string[] = [];
  for (const r of resolved) {
    const entry = byId.get(r.id)!;
    const stmt = buildStatement(entry, r.bindings, r.verdict === "disproved");
    const name = certName(r.id, r.label, r.verdict);
    names.push(name);
    const doc = `/-- ${r.id}${r.label ? ` [${r.label}]` : ""} — ${entry.title} — ${r.verdict.toUpperCase()} -/\n`;
    challenge += `${doc}theorem ${name} :\n    ${stmt} := sorry\n\n`;
    solution += `${doc}theorem ${name} :\n    ${stmt} := _root_.${stripRoot(r.proof ?? "")}\n\n`;
  }
  fs.writeFileSync(path.join(ws.root, "Challenge.lean"), challenge);
  fs.writeFileSync(path.join(ws.root, "Solution.lean"), solution);
  fs.writeFileSync(
    path.join(ws.root, "comparator.json"),
    JSON.stringify({ challenge_module: "Challenge", solution_module: "Solution", theorem_names: names, permitted_axioms: PERMITTED_AXIOMS }, null, 2) + "\n",
  );
  return names;
}

export async function certify(ws: Workspace, opts: { paranoid?: boolean; requireSandbox?: boolean }): Promise<CertifyOutcome> {
  const initialState = ws.load();
  const lint = ws.lint();
  if (lint.length) {
    return { accepted: false, message: "Lint failed; nothing was judged.", detail: lint.map((h) => `${h.file}:${h.line}: ${h.rule}`).join("\n") };
  }
  const hasResolved = Object.values(initialState.results).some((r) => r.verdict === "proved" || r.verdict === "disproved");
  if (!hasResolved) return { accepted: false, message: "No PROVED or DISPROVED verdicts to certify yet. Use `submit` first." };

  const isRoot = typeof process.getuid === "function" && process.getuid() === 0;
  const sandbox = !isRoot && (await haveBwrap());
  if (!sandbox && opts.requireSandbox) {
    return {
      accepted: false,
      message: "A sandboxed run was required but is not possible here (needs Linux, `bwrap` on PATH, and a non-root user). Push the workspace and let the bundled GitHub workflow run `lake comparator`.",
    };
  }

  if (!fs.existsSync(path.join(ws.root, "lake-manifest.json"))) {
    const b = await serial(() => run("lake", ["build", "Model"], ws.root, 600_000));
    if (b.missing) return { accepted: false, message: LAKE_MISSING };
  } else {
    const probe = await run("lake", ["--version"], ws.root, 10_000);
    if (probe.missing) return { accepted: false, message: LAKE_MISSING };
  }

  const hashBefore = ws.sourcesHash();
  const names = writeChallenge(ws, initialState);
  const certifiedSet = new Set(names);

  // Comparator assumes a clean build: judge a fresh copy without any .lake directory.
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "euclid-certify-"));
  try {
    copyDir(ws.root, tmp, (rel) => skipBuild(rel) || rel.startsWith("EuclidTmp_"));
    const args = ["comparator", "--json"];
    if (!sandbox) args.push("--inadvisably-no-sandbox");
    if (opts.paranoid) args.push("--paranoid");
    const r = await serial(() => run("lake", args, tmp, 1_200_000));
    if (r.missing) return { accepted: false, message: LAKE_MISSING };
    if (r.timedOut) return { accepted: false, message: "lake comparator timed out after 20 minutes." };
    const report = parseComparatorJson(r.stdout);
    if (!report) {
      return {
        accepted: false,
        message: "lake comparator did not return a report. This toolchain may predate `lake comparator`; the workspace pins the toolchain it needs in `lean-toolchain`.",
        detail: clipTail(r.stdout + r.stderr, 3000),
      };
    }
    const steps: Record<string, string> = {};
    const failures: string[] = [];
    const visit = (name: string, node: any) => {
      if (node && typeof node === "object" && typeof node.judgement === "string") {
        steps[name] = node.judgement;
        if (node.judgement !== "success") {
          const o = node.output ?? {};
          const text = o.proc ? `${o.proc.stdout ?? ""}${o.proc.stderr ?? ""}` : (o.str?.string ?? JSON.stringify(o));
          failures.push(`[${name}] ${clipTail(String(text).trim(), 2500)}`);
        }
      }
    };
    for (const [k, v] of Object.entries<any>(report.report ?? {})) {
      if (k === "kernel_reports") for (const [kn, kv] of Object.entries<any>(v ?? {})) visit(`kernel: ${kn}`, kv);
      else visit(k, v);
    }
    if (ws.sourcesHash() !== hashBefore) {
      return {
        accepted: false,
        sandboxed: !!report.sandboxed,
        theorems: names,
        steps,
        message: "Workspace sources changed while certify was running; re-submit stale theorems and run certify again.",
      };
    }
    const accepted = report.judgement === "accepted";
    const at = new Date().toISOString();
    const leanV = await run("lean", ["--version"], ws.root, 20_000);
    ws.update((state) => {
      if (accepted) {
        for (const r2 of Object.values(state.results)) {
          if ((r2.verdict === "proved" || r2.verdict === "disproved") && certifiedSet.has(certName(r2.id, r2.label, r2.verdict))) {
            r2.certified = { at, sandboxed: !!report.sandboxed, paranoid: !!opts.paranoid, sourcesHash: hashBefore };
            r2.sourcesHash = hashBefore;
          }
        }
      }
      state.lastCertify = {
        at, judgement: String(report.judgement), sandboxed: !!report.sandboxed, paranoid: !!opts.paranoid,
        sourcesHash: hashBefore, theorems: names, lean: leanV.stdout.trim(),
      };
    });
    return {
      accepted,
      sandboxed: !!report.sandboxed,
      theorems: names,
      steps,
      message: accepted
        ? `ACCEPTED: ${names.length} theorem(s) replayed through the kernel from a clean build` +
          (report.sandboxed ? ", sandboxed." : ", NOT sandboxed (no usable `bwrap` here). The bundled GitHub workflow reruns this sandboxed on Linux.")
        : "REJECTED by lake comparator. No verdict was upgraded. Fix the failing step, re-`submit` the affected theorems, and certify again.",
      detail: failures.length ? failures.join("\n\n") : undefined,
    };
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

// ---------------------------------------------------------------------------------------
// Report
// ---------------------------------------------------------------------------------------

function fileSha(p: string): string {
  return createHash("sha256").update(fs.readFileSync(p)).digest("hex");
}

const mdCell = (s: string) => s.replace(/\r?\n/g, " ").replace(/\|/g, "\\|").trim();

export function buildReport(ws: Workspace, deployment?: string): { markdown: string; json: unknown } {
  const state = ws.load();
  const hash = ws.sourcesHash();
  const results = Object.values(state.results);
  const fresh = (r: Result) => r.sourcesHash === hash;
  const certified = (r: Result) => !!r.certified && r.certified.sourcesHash === hash;
  const status = (r: Result): string => {
    if (r.verdict === "open") return "OPEN";
    if (r.verdict === "not_applicable") return "NOT APPLICABLE";
    const v = r.verdict.toUpperCase();
    if (certified(r)) return `${v} (kernel replay${r.certified!.sandboxed ? ", sandboxed" : ", unsandboxed"})`;
    if (fresh(r)) return `${v} (local check only)`;
    return `STALE ${v} — sources changed since it was checked`;
  };
  const row = (r: Result) => {
    const e = byId.get(r.id)!;
    const bind = Object.entries(r.bindings).map(([k, v]) => `${mdCell(k)} := \`${mdCell(v)}\``).join(", ");
    const witnessOrReason = r.proof ? `\`${mdCell(r.proof)}\`` : mdCell(r.reason ?? "");
    return `| ${r.id}${r.label ? ` [${mdCell(r.label)}]` : ""} | ${mdCell(e.title)} | ${status(r)} | ${bind || "—"} | ${witnessOrReason} |`;
  };
  const by = (v: Verdict) => results.filter((r) => r.verdict === v && byId.get(r.id)!.group !== "sanity").sort((a, b) => resultKey(a.id, a.label).localeCompare(resultKey(b.id, b.label)));
  const freshBy = (v: Verdict) => by(v).filter(fresh);
  const staleCount = by("proved").filter((r) => !fresh(r)).length + by("disproved").filter((r) => !fresh(r)).length;
  const assessed = new Set(results.map((r) => r.id));
  const core = CATALOG.filter((e) => e.group !== "sanity");
  const notAssessed = core.filter((e) => !assessed.has(e.id));

  const flags: string[] = [];
  for (const r of by("proved")) {
    const tag = `${r.id}${r.label ? ` [${r.label}]` : ""}`;
    for (const s of SANITY_FOR[r.id] ?? []) {
      const sr = state.results[resultKey(s, r.label)];
      if (!sr) flags.push(`${tag} is proved but ${s} was not submitted: it is unconfirmed that the model can express a loss at all.`);
      else if (sr.verdict === "disproved" && s === "SAN-01") flags.push(`${tag} is **vacuous**: SAN-01 is DISPROVED, so no state satisfies \`valid\`.`);
      else if (sr.verdict === "disproved") {
        flags.push(
          `${tag} holds **trivially**: ${s} is DISPROVED, so no modelled action changes ${s === "SAN-02" ? "attacker wealth" : "protocol equity"} in any state. ` +
            "That is a real guarantee only if the model contains every path that pays out; check the source map.",
        );
      } else if (sr.verdict !== "proved") flags.push(`${tag}: ${s} is ${sr.verdict.toUpperCase()}, so it is unconfirmed that the model can express a loss.`);
    }
  }
  const assumptions = state.mappings.filter((m) => m.kind !== "definition");
  const lc = state.lastCertify;
  const lcCurrent = lc && lc.sourcesHash === hash;
  const obVersion = obligationsVersion();

  const L: string[] = [];
  L.push(`# Euclid verification certificate — ${state.name}`, "");
  L.push("| | |", "| --- | --- |");
  L.push(`| Target | ${mdCell(state.target.repo ?? state.target.path ?? "(not recorded)")} |`);
  if (state.target.commit) L.push(`| Commit | \`${mdCell(state.target.commit)}\` |`);
  if (state.target.programId) L.push(`| Program id | \`${mdCell(state.target.programId)}\` |`);
  const prov = state.target.provenance;
  if (prov) {
    L.push(`| Source ↔ deployed program | ${provenanceLine(prov)} |`);
    if (prov.onChainHash) L.push(`| Deployed program hash | \`${prov.onChainHash}\` as of ${prov.checkedAt}${prov.isFrozen ? " (program is frozen: it cannot be upgraded)" : ""} |`);
    if (deployment) L.push(`| Deployment check | ${mdCell(deployment)} |`);
  } else if (state.target.programId) {
    L.push("| Source ↔ deployed program | **Not established:** the program id was recorded but never resolved with `resolve_program`. |");
    if (deployment) L.push(`| Deployment check | ${mdCell(deployment)} |`);
  } else {
    L.push("| Source ↔ deployed program | Not applicable: audit of local source, no program address given. |");
    if (deployment) L.push(`| Deployment check | ${mdCell(deployment)} |`);
  }
  L.push(`| Model + proofs hash | \`${hash.slice(0, 16)}…\` (sha256 over Model*.lean, Proofs*.lean) |`);
  L.push(`| Catalog | euclid-obligations ${obVersion}, \`${fileSha(OBLIGATIONS_PATH).slice(0, 16)}…\`; solana-flash-guard @ ${LIBRARY_COMMIT} |`);
  L.push(`| Permitted axioms | ${PERMITTED_AXIOMS.join(", ")} |`);
  L.push(
    `| Judge | ${
      lcCurrent
        ? `\`lake comparator\` ${lc!.judgement}, ${lc!.sandboxed ? "sandboxed" : "**not sandboxed**"}${lc!.paranoid ? ", paranoid (extra kernels)" : ""}, ${lc!.at} — ${lc!.lean}`
        : "**not certified for the current sources** — run `certify`"
    } |`,
  );
  L.push("");
  L.push(
    `**Summary:** ${freshBy("disproved").length} disproved, ${freshBy("proved").length} proved` +
      (staleCount ? ` (${staleCount} stale — sources changed since check)` : "") +
      `, ${by("open").length} open, ${by("not_applicable").length} not applicable, ${notAssessed.length} of ${core.length} catalog theorems not assessed.`,
    "",
  );
  L.push(
    "> Every verdict below is a statement about the Lean model in `Model*.lean`. Whether that model matches the source is established only by the source map at the end of this document, which no tool checks." +
      (prov && prov.provenance !== "verified"
        ? " Whether the source is the deployed program is " + (prov.provenance === "unmatched" ? "**not established** (unmatched source)." : "only partly established (no commit in the verification record).")
        : ""),
    "",
  );
  const table = (title: string, rs: Result[], last: string) => {
    if (!rs.length) return;
    L.push(`## ${title}`, "", `| Theorem | Property | Status | Bindings | ${last} |`, "| --- | --- | --- | --- | --- |", ...rs.map(row), "");
  };
  table("Disproved — exploit witnesses", by("disproved"), "Witness");
  table("Proved", by("proved"), "Proof");
  const sanity = results.filter((r) => byId.get(r.id)!.group === "sanity").sort((a, b) => resultKey(a.id, a.label).localeCompare(resultKey(b.id, b.label)));
  if (sanity.length || flags.length) {
    L.push("## Model sanity", "");
    if (sanity.length) L.push("| Theorem | Property | Status | Bindings | Proof |", "| --- | --- | --- | --- | --- |", ...sanity.map(row), "");
    if (flags.length) L.push(...flags.map((f) => `- ${f}`), "");
  }
  table("Open", by("open"), "Reason");
  table("Not applicable (agent's judgement, unverified)", by("not_applicable"), "Reason");
  if (notAssessed.length) {
    L.push("## Not assessed", "", ...notAssessed.map((e) => `- ${e.id} — ${e.title}`), "");
  }
  L.push("## Model ↔ source map", "");
  if (state.mappings.filter((m) => m.kind === "definition").length) {
    L.push("| Lean | Source | Note |", "| --- | --- | --- |");
    for (const m of state.mappings.filter((m) => m.kind === "definition")) {
      const srcCol = mdCell(`${m.source}${m.lines ? `:${m.lines}` : ""}`);
      L.push(`| \`${mdCell(m.lean)}\` | ${srcCol} | ${mdCell(m.note ?? "")} |`);
    }
    L.push("");
  } else L.push("_No mappings recorded. The correspondence between model and program is undocumented._", "");
  if (assumptions.length) {
    L.push("## Assumptions and omissions", "");
    for (const m of assumptions) L.push(`- **${m.kind}** \`${m.lean}\` — ${m.note ?? ""}${m.source ? ` (${m.source}${m.lines ? `:${m.lines}` : ""})` : ""}`);
    L.push("");
  }
  L.push(
    "## Reproduce",
    "",
    "```bash",
    "rm -rf .lake deps/*/.lake   # comparator wants a clean build",
    "lake comparator             # Linux with bubblewrap; reads comparator.json",
    "```",
    "",
    "`Challenge.lean` holds the statements, `Solution.lean` points each at its proof in `Proofs*.lean`.",
    "",
  );
  const json = {
    euclid: VERSION,
    obligationsVersion: obVersion,
    name: state.name,
    target: state.target,
    deploymentCheck: deployment ?? null,
    sourcesHash: hash,
    obligationsHash: fileSha(OBLIGATIONS_PATH),
    libraryCommit: LIBRARY_COMMIT,
    permittedAxioms: PERMITTED_AXIOMS,
    certify: lcCurrent ? lc : null,
    staleCount,
    results: results.map((r) => ({ ...r, status: status(r) })),
    notAssessed: notAssessed.map((e) => e.id),
    sanityWarnings: flags,
    mappings: state.mappings,
  };
  return { markdown: L.join("\n"), json };
}
