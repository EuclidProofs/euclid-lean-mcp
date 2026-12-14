// Tests for address → source resolution.
//
// A local HTTP server stands in for the verify API and returns the response shape the real
// service gives, and a local HTTP git smart server serves bare repositories offline.
// The addresses below are made up; nothing here describes a real program.
import { Client } from "@modelcontextprotocol/sdk/client/index.js";
import { StdioClientTransport } from "@modelcontextprotocol/sdk/client/stdio.js";
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import * as fs from "node:fs";
import * as http from "node:http";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import * as zlib from "node:zlib";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const home = fs.mkdtempSync(path.join(os.tmpdir(), "euclid-resolve-"));
const gitTmp = fs.mkdtempSync(path.join(os.tmpdir(), "euclid-resolve-git-"));
process.env.EUCLID_HOME = home;
const { isProgramAddress, parseRepoUrl, cleanCommit } = await import(path.join(root, "dist", "resolve.js"));

let passed = 0;
const step = (name) => console.log(`ok ${++passed} - ${name}`);

let api;
let gitSrv;
let client;

try {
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

  // --- local bare git repositories + smart-HTTP server ---------------------------------------
  const makeRepo = (name, marker) => {
    const work = path.join(gitTmp, `${name}-work`);
    const bare = path.join(gitTmp, `${name}.git`);
    fs.mkdirSync(work, { recursive: true });
    execFileSync("git", ["init", "-q", "-b", "main"], { cwd: work });
    fs.writeFileSync(path.join(work, "lib.rs"), `// ${marker} v1\n`);
    execFileSync("git", ["add", "."], { cwd: work });
    execFileSync("git", ["-c", "user.name=euclid", "-c", "user.email=test@example.com", "commit", "-q", "-m", "v1"], { cwd: work });
    const c1 = execFileSync("git", ["rev-parse", "HEAD"], { cwd: work, encoding: "utf8" }).trim();
    execFileSync("git", ["clone", "-q", "--bare", work, bare]);
    return { work, bare, c1 };
  };
  const pushCommit = (repo, marker) => {
    fs.writeFileSync(path.join(repo.work, "lib.rs"), `// ${marker}\n`);
    execFileSync("git", ["add", "."], { cwd: repo.work });
    execFileSync("git", ["-c", "user.name=euclid", "-c", "user.email=test@example.com", "commit", "-q", "-m", marker], { cwd: repo.work });
    const c = execFileSync("git", ["rev-parse", "HEAD"], { cwd: repo.work, encoding: "utf8" }).trim();
    execFileSync("git", ["push", "-q", repo.bare, "main"], { cwd: repo.work });
    return c;
  };
  const repoA = makeRepo("repoA", "repoA");
  const c2A = pushCommit(repoA, "repoA v2");
  const repoB = makeRepo("repoB", "repoB");

  const bareForPath = (p) => {
    if (p.startsWith("/org/repo-a")) return repoA.bare;
    if (p.startsWith("/org/repo-b")) return repoB.bare;
    return undefined;
  };
  gitSrv = http.createServer((req, res) => {
    const u = new URL(req.url, "http://127.0.0.1");
    const bare = bareForPath(u.pathname);
    if (!bare) {
      res.writeHead(404);
      res.end();
      return;
    }
    if (u.pathname.endsWith("/info/refs") && u.searchParams.get("service") === "git-upload-pack") {
      res.writeHead(200, { "content-type": "application/x-git-upload-pack-advertisement", connection: "close" });
      const pkt = "# service=git-upload-pack\n";
      res.write((pkt.length + 4).toString(16).padStart(4, "0") + pkt + "0000");
      spawn("git", ["upload-pack", "--stateless-rpc", "--advertise-refs", bare]).stdout.pipe(res);
    } else if (u.pathname.endsWith("/git-upload-pack")) {
      res.writeHead(200, { "content-type": "application/x-git-upload-pack-result", connection: "close" });
      const p = spawn("git", ["upload-pack", "--stateless-rpc", bare]);
      (req.headers["content-encoding"] === "gzip" ? req.pipe(zlib.createGunzip()) : req).pipe(p.stdin);
      p.stdout.pipe(res);
    } else {
      res.writeHead(404);
      res.end();
    }
  });
  await new Promise((r) => gitSrv.listen(0, "127.0.0.1", r));
  const gitUrl = `http://127.0.0.1:${gitSrv.address().port}/`;

  // --- stand-in verify API -------------------------------------------------------------------
  const REPO_A = "https://github.com/org/repo-a";
  const REPO_B = "https://github.com/org/repo-b";
  const ids = {
    verified: addr(1),
    unpinned: addr(2),
    none: addr(3),
    closed: addr(4),
    hostile: addr(5),
    down: addr(6),
    error: addr(7),
    frozen: addr(8),
    mismatch: addr(9),
    onrecord: addr(10),
    garbage: addr(11),
  };
  let hash = "aa".repeat(32);
  let closedVerified = false;
  let unverifiedNow = false;
  const ok = (extra) => ({
    is_verified: true,
    message: "On chain program verified",
    on_chain_hash: hash,
    executable_hash: hash,
    last_verified_at: "2026-01-02T03:04:05.000000",
    is_frozen: false,
    is_closed: false,
    ...extra,
  });
  api = http.createServer((req, res) => {
    const id = req.url.replace("/status/", "");
    const send = (code, body) => {
      res.writeHead(code, { "content-type": "application/json" });
      res.end(JSON.stringify(body));
    };
    if (id === ids.verified) {
      if (closedVerified) return send(200, { is_verified: false, is_closed: true });
      if (unverifiedNow) return send(200, { is_verified: false, message: "On chain program not verified", on_chain_hash: hash, executable_hash: "ee".repeat(32), repo_url: REPO_A, commit: repoA.c1, is_frozen: false, is_closed: false });
      return send(200, ok({ repo_url: REPO_A, commit: repoA.c1 }));
    }
    if (id === ids.frozen) return send(200, ok({ repo_url: REPO_A, commit: repoA.c1, is_frozen: true }));
    if (id === ids.unpinned) return send(200, ok({ repo_url: REPO_A, commit: "None" }));
    if (id === ids.hostile) return send(200, ok({ repo_url: "https://evil.example/x/y", commit: repoA.c1 }));
    if (id === ids.closed) return send(200, { is_verified: false, message: "Program is closed", on_chain_hash: "", executable_hash: "", repo_url: "", commit: "", last_verified_at: null, is_frozen: false, is_closed: true });
    if (id === ids.down) return req.socket.destroy();
    if (id === ids.error) return send(500, { error: "boom" });
    if (id === ids.garbage) return send(200, ["not", "the", "expected", "shape"]);
    if (id === ids.mismatch) return send(200, ok({ repo_url: REPO_A, commit: repoA.c1, executable_hash: "cc".repeat(32) }));
    if (id === ids.onrecord) return send(200, { is_verified: false, message: "On chain program not verified", on_chain_hash: hash, executable_hash: "dd".repeat(32), repo_url: REPO_A, commit: repoA.c1, last_verified_at: null, is_frozen: false, is_closed: false });
    return send(200, { is_verified: false, message: "On chain program not verified", on_chain_hash: "", executable_hash: "", repo_url: "", commit: "", last_verified_at: null, is_frozen: false, is_closed: false });
  });
  await new Promise((r) => api.listen(0, "127.0.0.1", r));
  const apiUrl = `http://127.0.0.1:${api.address().port}`;

  client = new Client({ name: "euclid-resolve", version: "0" });
  await client.connect(new StdioClientTransport({
    command: process.execPath,
    args: [path.join(root, "dist", "index.js")],
    env: {
      ...process.env,
      EUCLID_HOME: home,
      EUCLID_VERIFY_API: apiUrl,
      GIT_CONFIG_COUNT: "1",
      GIT_CONFIG_KEY_0: `url.${gitUrl}.insteadOf`,
      GIT_CONFIG_VALUE_0: "https://github.com/",
    },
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
  assert.ok((await call("resolve_program", { program_id: ids.none, repo: REPO_A, commit: "--oops" })).isError);
  assert.ok((await call("resolve_program", { program_id: ids.verified, commit: repoA.c1 })).isError);
  step("bad address, bad repository URL, bad commit and stray commit are refused before any network call");

  const none = (await call("resolve_program", { program_id: ids.none })).data;
  assert.equal(none.resolved, false);
  assert.equal(none.reason, "no_source");
  assert.match(none.message, /closed source, Euclid cannot verify it/);
  assert.equal((await call("resolve_program", { program_id: ids.closed })).data.reason, "closed");
  for (const id of [ids.error, ids.down, ids.garbage]) {
    const r = (await call("resolve_program", { program_id: id })).data;
    assert.equal(r.reason, "unreachable", JSON.stringify(r));
    assert.match(r.message, /says nothing about the program/);
  }
  const hostile = (await call("resolve_program", { program_id: ids.hostile })).data;
  assert.equal(hostile.resolved, false);
  assert.equal(hostile.reason, "unusable_record");
  assert.match(hostile.message, /evil\.example is not on the allowed list/);
  assert.ok(!fs.existsSync(path.join(home, "sources", ids.hostile)));
  const mm = (await call("resolve_program", { program_id: ids.mismatch })).data;
  assert.equal(mm.reason, "no_source");
  assert.match(mm.verification_service.message, /hashes differ/);
  const onrec = (await call("resolve_program", { program_id: ids.onrecord })).data;
  assert.equal(onrec.reason, "no_source");
  assert.match(onrec.message, /does name a repository from an earlier or failed verification.*not confirmed to match/);
  step("closed, service errors, hostile repository, disagreeing hashes, and unconfirmed repository handled cleanly");

  const doc = (await call("doctor")).data;
  assert.equal(doc.checks.find((c) => c.check.startsWith("Network: verification service")).ok, true);
  assert.ok(doc.checks.every((c) => c.ok || typeof c.fix === "string"), "every failed check carries a fix");
  assert.equal(typeof doc.can_prove, "boolean");
  step(`doctor reports each dependency with a fix (can_prove: ${doc.can_prove}, can_resolve_addresses: ${doc.can_resolve_addresses})`);

  // --- offline local bare-git provenance & upgrade checks ------------------------------------
  const v = (await call("resolve_program", { program_id: ids.verified, repo: REPO_B })).data;
  assert.equal(v.resolved, true, JSON.stringify(v));
  assert.equal(v.provenance, "verified");
  assert.equal(v.commit, repoA.c1);
  assert.equal(path.basename(v.source_path), repoA.c1.slice(0, 12), "source folders are named by the commit they hold");
  assert.equal(fs.readFileSync(path.join(v.source_path, "lib.rs"), "utf8"), "// repoA v1\n");
  assert.ok(v.notes.some((n) => /Ignored the supplied repository/.test(n)));
  // a pinned folder that was edited afterwards is not trusted: it is replaced by a clean checkout
  fs.writeFileSync(path.join(v.source_path, "lib.rs"), "tampered");
  const v2 = (await call("resolve_program", { program_id: ids.verified })).data;
  assert.equal(v2.source_path, v.source_path);
  assert.equal(fs.readFileSync(path.join(v2.source_path, "lib.rs"), "utf8"), "// repoA v1\n");
  step("verified build: cloned at exact recorded commit, ignored conflicting repo, and replaced tampered clone");

  const init = await call("workspace_init", { name: "from-address", program_id: ids.verified });
  assert.ok(!init.isError, init.text);
  assert.match(init.text, new RegExp(`Verified build: this source at commit \`${repoA.c1.slice(0, 12)}\` matches the deployed program`));
  let rep = (await call("report", { check_deployment: true })).text;
  assert.match(rep, /\| Program id \| `/);
  assert.match(rep, /\| Source ↔ deployed program \| Verified build/);
  assert.match(rep, /\| Deployment check \| unchanged since resolution/);
  hash = "bb".repeat(32); // the program is "upgraded"
  rep = (await call("report", { check_deployment: true })).text;
  assert.match(rep, /\*\*CHANGED since resolution\*\*/);
  const again = (await call("resolve_program", { program_id: ids.verified })).data;
  assert.ok(again.notes.some((n) => /deployed program changed since it was last resolved/.test(n)));
  hash = "aa".repeat(32);
  unverifiedNow = true;
  rep = (await call("report", { check_deployment: true })).text;
  assert.match(rep, /\*\*the program is no longer reported as verified\*\*/);
  unverifiedNow = false;
  closedVerified = true;
  rep = (await call("report", { check_deployment: true })).text;
  assert.match(rep, /\*\*the program has been closed\*\*/);
  step("certificate states deployed link and detects upgrades, lost verification, and program closure");

  // frozen program flag in certificate + provenance cleared if target overrides differ
  const frz = (await call("resolve_program", { program_id: ids.frozen })).data;
  assert.equal(frz.frozen, true);
  assert.ok(!(await call("workspace_init", { name: "frozen-ws", program_id: ids.frozen })).isError);
  assert.match((await call("report")).text, /\(program is frozen: it cannot be upgraded\)/);
  const ov = await call("workspace_init", { name: "override-ws", program_id: ids.frozen, target_path: "/tmp/other" });
  assert.match(ov.text, /Warning: resolved provenance for program_id was cleared/);
  assert.match((await call("report")).text, /\*\*Not established:\*\* the program id was recorded/);
  step("frozen program label and target override provenance clearing");

  // unpinned head refresh when !commit, plus unmatched short-hash & repo switch
  const u1 = (await call("resolve_program", { program_id: ids.unpinned })).data;
  assert.equal(u1.provenance, "verified_unpinned");
  assert.equal(u1.commit, c2A);
  assert.ok(u1.notes.some((n) => /names no commit/.test(n)));
  const c3A = pushCommit(repoA, "repoA v3");
  const u2 = (await call("resolve_program", { program_id: ids.unpinned })).data;
  assert.equal(u2.commit, c3A, "unpinned head must refresh instead of returning cached HEAD");
  assert.notEqual(u2.source_path, u1.source_path);
  assert.ok(u2.notes.some((n) => /repository head moved since the last resolution/.test(n)), JSON.stringify(u2.notes));
  assert.equal(fs.readFileSync(path.join(u2.source_path, "lib.rs"), "utf8"), "// repoA v3\n");

  const mRes = await call("resolve_program", { program_id: ids.none, repo: `${REPO_A}/tree/${repoA.c1.slice(0, 10)}` });
  assert.ok(!mRes.isError && mRes.data, mRes.text);
  const m = mRes.data;
  assert.equal(m.provenance, "unmatched");
  assert.equal(m.commit, repoA.c1);
  // switching repo with no commit on the same program_id clones from repoB cleanly
  const mSwitch = (await call("resolve_program", { program_id: ids.none, repo: REPO_B })).data;
  assert.equal(mSwitch.provenance, "unmatched");
  assert.equal(fs.readFileSync(path.join(mSwitch.source_path, "lib.rs"), "utf8"), "// repoB v1\n");
  await call("workspace_init", { name: "unmatched", program_id: ids.none });
  rep = (await call("report")).text;
  assert.match(rep, /\*\*Unmatched source:\*\* supplied by the user/);
  assert.match(rep, /Whether the source is the deployed program is \*\*not established\*\*/);
  step("unpinned head refreshes to a new commit folder, short-hash checkout works, and repo switch clones cleanly");

  if (process.env.EUCLID_TEST_NETWORK === "1") {
    const COMMIT = "576c94e7dd6b8622d96b309b880b78ba990429de";
    const netClient = new Client({ name: "euclid-resolve-net", version: "0" });
    await netClient.connect(new StdioClientTransport({
      command: process.execPath,
      args: [path.join(root, "dist", "index.js")],
      env: { ...process.env, EUCLID_HOME: home, EUCLID_VERIFY_API: apiUrl },
    }));
    const netRes = await netClient.callTool(
      { name: "resolve_program", arguments: { program_id: ids.none, repo: `https://github.com/EuclidProofs/Flash-Loans-Lean/tree/${COMMIT.slice(0, 10)}` } },
      undefined,
      { timeout: 900_000 },
    );
    const netData = JSON.parse(netRes.content.map((c) => c.text).join("\n"));
    assert.equal(netData.commit, COMMIT);
    await netClient.close();
    step("live GitHub clone smoke test");
  }

  console.log(`\n${passed} resolution checks passed`);
} finally {
  await client?.close().catch(() => {});
  api?.close();
  gitSrv?.close();
  fs.rmSync(home, { recursive: true, force: true });
  fs.rmSync(gitTmp, { recursive: true, force: true });
}
