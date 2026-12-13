// Tests for address → source resolution.
//
// A local HTTP server stands in for the verify API and returns the response shape the real
// service gives. The addresses below are made up; nothing here describes a real program.
// Cloning from GitHub is exercised only when EUCLID_TEST_NETWORK=1.
import { Client } from "@modelcontextprotocol/sdk/client/index.js";
import { StdioClientTransport } from "@modelcontextprotocol/sdk/client/stdio.js";
import assert from "node:assert/strict";
import * as fs from "node:fs";
import * as http from "node:http";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const home = fs.mkdtempSync(path.join(os.tmpdir(), "euclid-resolve-"));
process.env.EUCLID_HOME = home;
const { isProgramAddress, parseRepoUrl, cleanCommit } = await import(path.join(root, "dist", "resolve.js"));

let passed = 0;
const step = (name) => console.log(`ok ${++passed} - ${name}`);

// --- pure functions ------------------------------------------------------------------------
const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const addr = (seed) => {
  let n = 0n;
  for (let i = 0; i < 32; i++) n = (n << 8n) | BigInt((seed * 37 + i * 11 + 1) & 0xff);
  let s = "";
  while (n > 0n) {
    s = B58[Number(n % 58n)] + s;
    n /= 58n;
  }
  return s;
};
assert.ok(isProgramAddress("11111111111111111111111111111111")); // 32 zero bytes
assert.ok(isProgramAddress(addr(1)) && isProgramAddress(addr(7)));
for (const bad of ["", "abc", addr(1).slice(0, 20), addr(1) + "1111", addr(1).replace(/.$/, "0"), addr(1).replace(/.$/, "l"), "../../etc/passwd"]) {
  assert.ok(!isProgramAddress(bad), bad);
}
step("program addresses: 32-byte base58 only");

assert.deepEqual(parseRepoUrl("https://github.com/Squads-Protocol/v4/commit/3742e5521a3e833f24a4c6bc024dd1aa5385d010"), {
  url: "https://github.com/Squads-Protocol/v4", commit: "3742e5521a3e833f24a4c6bc024dd1aa5385d010",
});
assert.deepEqual(parseRepoUrl("https://github.com/Ellipsis-Labs/phoenix-v1.git"), { url: "https://github.com/Ellipsis-Labs/phoenix-v1", commit: undefined });
assert.equal(parseRepoUrl("https://GitHub.com/a/b/tree/abcdef1").commit, "abcdef1");
for (const bad of [
  "http://github.com/a/b", "git@github.com:a/b.git", "file:///etc/passwd", "ssh://github.com/a/b",
  "https://user:pw@github.com/a/b", "https://evil.example/a/b", "https://github.com/a", "https://github.com/--upload-pack=x/b",
  "https://github.com/a/b%20--config", "ext::sh -c id",
]) {
  assert.throws(() => parseRepoUrl(bad), undefined, bad);
}
assert.equal(cleanCommit("None"), undefined);
assert.equal(cleanCommit("--upload-pack=x"), undefined);
assert.equal(cleanCommit("576C94E7DD"), "576c94e7dd");
step("repository URLs: https on known hosts only; commits must be hex");

// --- stand-in verify API -------------------------------------------------------------------
const REPO = "https://github.com/EuclidProofs/Flash-Loans-Lean";
const COMMIT = "576c94e7dd6b8622d96b309b880b78ba990429de";
const ids = { verified: addr(1), unpinned: addr(2), none: addr(3), closed: addr(4), hostile: addr(5), down: addr(6), error: addr(7) };
let hash = "aa".repeat(32);
const ok = (extra) => ({ is_verified: true, message: "On chain program verified", on_chain_hash: hash, executable_hash: hash, last_verified_at: "2026-01-02T03:04:05.000000", is_frozen: false, is_closed: false, ...extra });
const api = http.createServer((req, res) => {
  const id = req.url.replace("/status/", "");
  const send = (code, body) => {
    res.writeHead(code, { "content-type": "application/json" });
    res.end(JSON.stringify(body));
  };
  if (id === ids.verified) return send(200, ok({ repo_url: REPO, commit: COMMIT }));
  if (id === ids.unpinned) return send(200, ok({ repo_url: REPO, commit: "None" }));
  if (id === ids.hostile) return send(200, ok({ repo_url: "https://evil.example/x/y", commit: COMMIT }));
  if (id === ids.closed) return send(200, { is_verified: false, message: "Program is closed", on_chain_hash: "", executable_hash: "", repo_url: "", commit: "", last_verified_at: null, is_frozen: false, is_closed: true });
  if (id === ids.down) return req.socket.destroy();
  if (id === ids.error) return send(500, { error: "boom" });
  return send(200, { is_verified: false, message: "On chain program not verified", on_chain_hash: "", executable_hash: "", repo_url: "", commit: "", last_verified_at: null, is_frozen: false, is_closed: false });
});
await new Promise((r) => api.listen(0, "127.0.0.1", r));
const apiUrl = `http://127.0.0.1:${api.address().port}`;

const client = new Client({ name: "euclid-resolve", version: "0" });
await client.connect(new StdioClientTransport({
  command: process.execPath, args: [path.join(root, "dist", "index.js")],
  env: { ...process.env, EUCLID_HOME: home, EUCLID_VERIFY_API: apiUrl },
}));
const call = async (name, args = {}) => {
  const r = await client.callTool({ name, arguments: args }, undefined, { timeout: 900_000 });
  const text = r.content.map((c) => c.text).join("\n");
  let data;
  try {
    data = JSON.parse(text);
  } catch {
    /* plain text */
  }
  return { text, data, isError: !!r.isError };
};

assert.ok((await client.listTools()).tools.some((t) => t.name === "resolve_program"));
assert.ok((await call("resolve_program", { program_id: "not-an-address" })).isError);
assert.ok((await call("resolve_program", { program_id: ids.none, repo: "http://github.com/a/b" })).isError);
assert.ok((await call("resolve_program", { program_id: ids.none, repo: REPO, commit: "--oops" })).isError);
step("bad address, bad repository URL and bad commit are refused before any network call");

const none = (await call("resolve_program", { program_id: ids.none })).data;
assert.equal(none.resolved, false);
assert.equal(none.reason, "no_source");
assert.match(none.message, /closed source, Euclid cannot verify it/);
assert.equal((await call("resolve_program", { program_id: ids.closed })).data.reason, "closed");
assert.equal((await call("resolve_program", { program_id: ids.error })).data.reason, "no_source");
assert.equal((await call("resolve_program", { program_id: ids.down })).data.reason, "unreachable");
// a "verified" answer that points at an unknown host is not followed
const hostile = (await call("resolve_program", { program_id: ids.hostile })).data;
assert.equal(hostile.resolved, false);
assert.ok(!fs.existsSync(path.join(home, "sources", ids.hostile)));
step("no verified build, closed program, service error, service down, hostile repository: no audit, with the reason");

if (process.env.EUCLID_TEST_NETWORK === "1") {
  const v = (await call("resolve_program", { program_id: ids.verified })).data;
  assert.equal(v.resolved, true, JSON.stringify(v));
  assert.equal(v.provenance, "verified");
  assert.equal(v.commit, COMMIT);
  assert.ok(fs.existsSync(path.join(v.source_path, "SolanaFlashGuard", "Core", "FlashLoan.lean")));
  assert.ok(!fs.readFileSync(path.join(v.source_path, "SolanaFlashGuard", "Core", "FlashLoan.lean"), "utf8").includes("AtomicSystem"), "the pinned commit is the pre-fix one");
  step("verified build: cloned at exactly the recorded commit");

  const init = await call("workspace_init", { name: "from-address", program_id: ids.verified });
  assert.ok(!init.isError, init.text);
  assert.match(init.text, /Verified build: this source at commit `576c94e7dd6b` matches the deployed program/);
  let rep = (await call("report", { check_deployment: true })).text;
  assert.match(rep, /\| Program id \| `/);
  assert.match(rep, /\| Source ↔ deployed program \| Verified build/);
  assert.match(rep, /\| Deployment check \| unchanged since resolution/);
  hash = "bb".repeat(32); // the program is "upgraded"
  rep = (await call("report", { check_deployment: true })).text;
  assert.match(rep, /\*\*CHANGED since resolution\*\*/);
  const again = (await call("resolve_program", { program_id: ids.verified })).data;
  assert.ok(again.notes.some((n) => /deployed program changed since it was last resolved/.test(n)));
  step("certificate states the link to the deployed program and detects an upgrade");

  const u = (await call("resolve_program", { program_id: ids.unpinned })).data;
  assert.equal(u.provenance, "verified_unpinned");
  assert.match(u.commit, /^[0-9a-f]{40}$/);
  assert.ok(u.notes.some((n) => /names no commit/.test(n)));
  const m = (await call("resolve_program", { program_id: ids.none, repo: REPO + "/tree/" + COMMIT.slice(0, 10) })).data;
  assert.equal(m.provenance, "unmatched");
  assert.equal(m.commit, COMMIT);
  await call("workspace_init", { name: "unmatched", program_id: ids.none });
  rep = (await call("report")).text;
  assert.match(rep, /\*\*Unmatched source:\*\* supplied by the user/);
  assert.match(rep, /Whether the source is the deployed program is \*\*not established\*\*/);
  step("unpinned and unmatched sources are labelled as such, including a short-hash checkout");
} else {
  console.log("# skipped: cloning tests (set EUCLID_TEST_NETWORK=1 to run them against GitHub)");
}

await client.close();
api.close();
fs.rmSync(home, { recursive: true, force: true });
console.log(`\n${passed} resolution checks passed`);
