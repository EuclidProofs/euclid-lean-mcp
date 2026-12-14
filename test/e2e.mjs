// End-to-end test: drives the built server over stdio exactly as an agent would.
// Needs `lake` (Lean 4 via elan) on PATH or in ~/.elan/bin. Run: npm run build && npm test
import { Client } from "@modelcontextprotocol/sdk/client/index.js";
import { StdioClientTransport } from "@modelcontextprotocol/sdk/client/stdio.js";
import assert from "node:assert/strict";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const home = fs.mkdtempSync(path.join(os.tmpdir(), "euclid-e2e-"));
const example = path.join(root, "examples", "toy-vault");
process.env.EUCLID_HOME = home;

const { DEFAULT_DOCKER_IMAGE, buildDockerCertifyArgs, oleanCacheHash } = await import(
  path.join(root, "dist", "core.js")
);

const transport = new StdioClientTransport({
  command: process.execPath,
  args: [path.join(root, "dist", "index.js")],
  env: { ...process.env, EUCLID_HOME: home },
});
const client = new Client({ name: "euclid-e2e", version: "0" });
await client.connect(transport);

let passed = 0;
const step = (name) => console.log(`ok ${++passed} - ${name}`);
const call = async (name, args = {}) => {
  const r = await client.callTool({ name, arguments: args }, undefined, { timeout: 1_500_000 });
  const text = r.content.map((c) => c.text).join("\n");
  let data;
  try {
    data = JSON.parse(text);
  } catch {
    /* plain text result */
  }
  return { text, data, isError: !!r.isError };
};

try {
  // --- packaging & unit checks -------------------------------------------------------------
  const distIndex = path.join(root, "dist", "index.js");
  assert.notEqual(fs.statSync(distIndex).mode & 0o111, 0, "dist/index.js must be executable");
  assert.deepEqual(buildDockerCertifyArgs("/tmp/euclid-work", DEFAULT_DOCKER_IMAGE), [
    "run", "--rm", "--network=none", "--cap-add=SYS_ADMIN",
    "-v", "/tmp/euclid-work:/work", "-w", "/work",
    DEFAULT_DOCKER_IMAGE, "lake", "comparator", "--json",
  ]);
  assert.deepEqual(buildDockerCertifyArgs("/tmp/euclid-work", "custom/img:1", true), [
    "run", "--rm", "--network=none", "--cap-add=SYS_ADMIN",
    "-v", "/tmp/euclid-work:/work", "-w", "/work",
    "custom/img:1", "lake", "comparator", "--json", "--paranoid",
  ]);
  step("dist/index.js has executable bit and buildDockerCertifyArgs builds expected args");

  // --- discovery ---------------------------------------------------------------------------
  const tools = (await client.listTools()).tools.map((t) => t.name).sort();
  assert.deepEqual(tools, [
    "catalog", "certify", "check", "diff_check", "doctor", "goal_at", "guide", "library",
    "map_code", "report", "resolve_program", "snapshot", "status", "submit", "theorem",
    "workspace_init", "ws_read", "ws_write",
  ]);
  assert.equal((await client.listPrompts()).prompts[0].name, "verify-solana-program");
  const promptRes = await client.getPrompt({
    name: "verify-solana-program",
    arguments: { program: "ToyVau1t11111111111111111111111111111111111" },
  });
  assert.match(promptRes.messages[0].content.text, /Call `guide`.*resolve_program.*certify/s);
  step("18 tools and the prompt are listed and retrievable");

  assert.match((await call("guide")).text, /Refute first/);
  assert.match((await call("guide", { section: 5 })).text, /^## 5\. What the judge rejects/);
  assert.ok((await call("guide", { section: 99 })).isError);
  const cat = (await call("catalog")).data;
  assert.equal(cat.length, 27);
  assert.equal((await call("catalog", { group: "sanity" })).data.length, 4);
  assert.equal((await call("catalog", { group: "security" })).data.length, 3);
  step("guide, 27-entry catalog, and group filters (sanity=4, security=3)");

  const thmNoBind = (await call("theorem", { id: "ORC-04" })).data;
  assert.match(thmNoBind.property, /def StalenessEnforced/);
  assert.equal(thmNoBind.your_theorem_types, undefined);
  assert.ok((await call("theorem", { id: "NOPE-99" })).isError);
  const thm = (await call("theorem", { id: "RT-01", bindings: { valid: "Model.validNonEmpty", roundTrip: "Model.depositThenWithdraw" } })).data;
  assert.match(thm.property, /def RoundTripNoProfit/);
  assert.match(thm.refutation_form, /∃ \(s : S\) \(x : Nat\), valid s ∧ roundTrip s x > x/);
  assert.equal(thm.your_theorem_types.to_prove, "Euclid.Obligations.RoundTripNoProfit Model.validNonEmpty Model.depositThenWithdraw");
  const thmAuth = (await call("theorem", { id: "AUTH-01" })).data;
  assert.match(thmAuth.property, /def AuthorityEnforced/);
  step("theorem returns Lean text read from Obligations.lean and the instantiated type");

  assert.match((await call("library", { action: "search", query: "mulDivFloor_le_of_mul_le", declarations_only: true })).text, /FixedPoint\.lean:\d+: theorem mulDivFloor_le_of_mul_le/);
  assert.match((await call("library", { action: "list" })).text, /euclid-obligations\/Euclid\/Obligations\.lean/);
  const libRead = await call("library", { action: "read", path: "solana-flash-guard/SolanaFlashGuard/Core/FixedPoint.lean", from_line: 15, to_line: 20 });
  assert.ok(!libRead.isError, libRead.text);
  assert.match(libRead.text, /16\s+abbrev BPS : Nat := 10000/);
  assert.ok((await call("library", { action: "read", path: "../../etc/passwd" })).isError);
  assert.ok((await call("library", { action: "read", path: "solana-flash-guard" })).isError); // directory
  assert.ok((await call("library", { action: "read", path: "euclid-obligations/.lake" })).isError); // .lake rejected
  assert.ok((await call("library", { action: "read", path: "solana-flash-guard/SolanaFlashGuard/Core/FixedPoint.lean", from_line: 999999 })).isError);
  assert.ok((await call("library", { action: "read", path: "solana-flash-guard/SolanaFlashGuard/Core/FixedPoint.lean", from_line: 20, to_line: 10 })).isError);
  step("library list / search / read / bounds & path containment");

  // --- workspace + .olean cache ------------------------------------------------------------
  const cacheDir = path.join(home, ".olean-cache", oleanCacheHash());
  assert.ok(!fs.existsSync(cacheDir), "cache should not exist before first workspace_init");
  const init1 = await call("workspace_init", { name: "cache-seed", target_path: path.join(example, "program"), target_commit: "seed" });
  assert.ok(!init1.isError, init1.text);
  assert.ok(fs.existsSync(path.join(cacheDir, "solana-flash-guard")), "first workspace_init must populate solana-flash-guard .olean cache");
  assert.ok(fs.existsSync(path.join(cacheDir, "euclid-obligations")), "first workspace_init must populate euclid-obligations .olean cache");

  const init = await call("workspace_init", { name: "toy-vault", target_path: path.join(example, "program"), target_commit: "example" });
  assert.ok(!init.isError, init.text);
  const ws = path.join(home, "toy-vault");
  assert.ok(fs.existsSync(path.join(ws, "lake-manifest.json")));
  assert.ok(fs.existsSync(path.join(ws, "deps", "euclid-obligations", ".lake", "build")));
  assert.ok((await call("status", { workspace: "../escape" })).isError);
  assert.ok((await call("status", { workspace: "." })).isError);
  assert.equal((await call("status", { workspace: "" })).data.workspace, ws);
  step("workspace_init populates and reuses pre-warmed .olean cache; resolveWs enforces containment");

  assert.ok((await call("ws_write", { path: "lakefile.toml", content: "x" })).isError);
  assert.ok((await call("ws_write", { path: "../escape.lean", content: "x" })).isError);
  const initCtor = await call("ws_write", { path: "Model/Ix.lean", content: "inductive Model.Ix where\n  | initialize (n : Nat)\n  | deposit (n : Nat)\ndef Model.f : Model.Ix → Nat\n  | .initialize n => n\n  | .deposit n => n\n" });
  assert.ok(!/Lint findings/.test(initCtor.text), initCtor.text);
  assert.match((await call("ws_write", { path: "Model/Ix.lean", content: "initialize foo : Nat ← pure 1\n" })).text, /forbidden token `initialize`/);
  // char literal containing `"` must not blind lint for subsequent tokens
  const charCheat = await call("ws_write", { path: "Model/Ix.lean", content: "def Model.q : Char := '\"'\n#eval 1\n" });
  assert.match(charCheat.text, /forbidden command `#eval`/);
  fs.rmSync(path.join(home, "toy-vault", "Model"), { recursive: true });

  const modelBase = fs.readFileSync(path.join(example, "lean", "Model.lean"), "utf8");
  const proofsBase = fs.readFileSync(path.join(example, "lean", "Proofs.lean"), "utf8");
  await call("ws_write", { path: "Model.lean", content: modelBase });
  await call("ws_write", { path: "Proofs.lean", content: proofsBase });
  const chk = (await call("check")).data;
  assert.equal(chk.ok, true, JSON.stringify(chk));
  step("ws_write is confined to Model*/Proofs*, char literal lint works, and check compiles both");

  // `check` allows `sorry` for incremental debugging, and `goal_at` inspects the unsolved goal (`⊢`) in Proofs.lean
  const proofsWithSorry = proofsBase.replace(
    "end Proofs",
    "theorem wip_goal (v : Model.Vault) (h : Model.valid v) : v.feeBps < BPS := by\n  sorry\n\nend Proofs",
  );
  const sorryLine = proofsWithSorry.split("\n").findIndex((l) => l.trim() === "sorry") + 1;
  assert.ok(sorryLine > 1);
  await call("ws_write", { path: "Proofs.lean", content: proofsWithSorry });
  const sorryChk = (await call("check", { path: "Proofs.lean" })).data;
  assert.equal(sorryChk.ok, true, JSON.stringify(sorryChk));
  assert.equal(sorryChk["Proofs.lean"].ok, true);
  assert.ok(sorryChk.lint.some((h) => h.unfinished && /sorry/.test(h.rule)));
  assert.ok(sorryChk["Proofs.lean"].diagnostics.some((d) => /declaration uses [`']sorry[`']/.test(d.message)));
  const goalRes = (await call("goal_at", { path: "Proofs.lean", line: sorryLine })).data;
  assert.equal(goalRes.ok, true, JSON.stringify(goalRes));
  assert.equal(goalRes.file, "Proofs.lean");
  assert.equal(goalRes.line, sorryLine);
  assert.ok(goalRes.goals.length > 0 && goalRes.goals.some((g) => g.includes("⊢")), JSON.stringify(goalRes));
  await call("ws_write", { path: "Proofs.lean", content: proofsBase });
  step("check allows sorry warnings and goal_at returns unsolved tactic goal (⊢) in Proofs.lean");

  // a broken proof comes back with position and goal
  await call("ws_write", { path: "Proofs/Broken.lean", content: "import Model\ntheorem Proofs.broken (n : Nat) : n + 1 > n + 2 := by\n  omega\n" });
  const broken = (await call("check", { path: "Proofs/Broken.lean" })).data;
  assert.equal(broken.ok, false);
  assert.equal(broken["Proofs/Broken.lean"].diagnostics[0].file, "Proofs/Broken.lean");
  assert.equal(broken["Proofs/Broken.lean"].diagnostics[0].line, 3);
  assert.match(broken["Proofs/Broken.lean"].diagnostics[0].message, /omega could not prove the goal/);
  fs.rmSync(path.join(ws, "Proofs", "Broken.lean"));
  step("check reports a failing tactic with normalized file path, line, and message");

  // --- diff_check (real rustc vs Lean Model.lean) ------------------------------------------
  const rustPrelude = `
const BPS: u128 = 10_000;
fn minted_shares(total_assets: u128, total_shares: u128, assets: u128) -> u128 {
    if total_shares == 0 { assets } else { assets * total_shares / total_assets }
}
fn withdraw_fee_floor(gross: u128, fee_bps: u128) -> u128 {
    gross * fee_bps / BPS
}
fn withdraw_fee_ceil(gross: u128, fee_bps: u128) -> u128 {
    (gross * fee_bps + BPS - 1) / BPS
}
`;
  const diffBroken = (await call("diff_check", {
    cases: [{ label: "broken_compile_not_recorded", lean_expr: "Model.noSuchDef 1", expected: "0" }],
  })).data;
  assert.equal(diffBroken.ok, false);
  assert.equal(JSON.parse(fs.readFileSync(path.join(ws, "euclid.json"), "utf8")).diffChecks?.length ?? 0, 0);

  const diffTemp = (await call("diff_check", {
    cases: [{ label: "temp_to_clear", lean_expr: "Model.withdrawFee { totalAssets := 0, totalShares := 0, feeBps := 30 } 100", expected: "0" }],
  })).data;
  assert.equal(diffTemp.ok, true);
  assert.equal(JSON.parse(fs.readFileSync(path.join(ws, "euclid.json"), "utf8")).diffChecks.length, 1);

  const diffPass = (await call("diff_check", {
    clear_previous: true,
    rust_prelude: rustPrelude,
    cases: [
      {
        label: "shr01_witness",
        lean_expr: "Model.mintedShares { totalAssets := 1000, totalShares := 1, feeBps := 30 } 999",
        rust_expr: "minted_shares(1000, 1, 999)",
        expected: "0",
      },
      {
        label: "fee01_witness",
        lean_expr: "Model.withdrawFee { totalAssets := 0, totalShares := 0, feeBps := 30 } 100",
        rust_expr: "withdraw_fee_floor(100, 30)",
        expected: "0",
      },
    ],
  })).data;
  assert.equal(diffPass.ok, true, JSON.stringify(diffPass));
  assert.equal(diffPass.rust_compiled, true);
  assert.equal(diffPass.total, 2);
  assert.equal(diffPass.matched, 2);
  assert.equal(diffPass.mismatched, 0);
  assert.equal(JSON.parse(fs.readFileSync(path.join(ws, "euclid.json"), "utf8")).diffChecks.length, 1);

  const diffFail = (await call("diff_check", {
    rust_prelude: rustPrelude,
    cases: [
      {
        label: "fee_floor_vs_ceil_mismatch",
        lean_expr: "Model.withdrawFee { totalAssets := 0, totalShares := 0, feeBps := 30 } 100",
        rust_expr: "withdraw_fee_ceil(100, 30)",
      },
    ],
  })).data;
  assert.equal(diffFail.ok, false, JSON.stringify(diffFail));
  assert.equal(diffFail.rust_compiled, true);
  assert.equal(diffFail.total, 1);
  assert.equal(diffFail.matched, 0);
  assert.equal(diffFail.mismatched, 1);
  assert.equal(diffFail.cases[0].lean_output, "0");
  assert.equal(diffFail.cases[0].rust_output, "1");
  assert.equal(diffFail.cases[0].match, false);
  step("diff_check runs real rustc against Lean Model.lean (both matching ok:true and mismatch ok:false)");

  // --- map_code upsert / delete / reset ----------------------------------------------------
  await call("map_code", { action: "upsert", lean: "Model.Temp1", kind: "definition", source: "program/src/lib.rs", lines: "1-2" });
  await call("map_code", { lean: "Model.Temp2", kind: "assumption", source: "", note: "temp" });
  assert.equal((await call("status")).data.map_entries, 2);
  await call("map_code", { action: "upsert", lean: "Model.Temp1", kind: "definition", source: "program/src/lib.rs", lines: "1-3", note: "updated" });
  assert.equal((await call("status")).data.map_entries, 2);
  const delRes = await call("map_code", { action: "delete", lean: "Model.Temp1" });
  assert.match(delRes.text, /Removed 1 map entry/);
  assert.equal((await call("status")).data.map_entries, 1);
  const resetRes = await call("map_code", { action: "reset" });
  assert.match(resetRes.text, /Cleared 1 map entries/);
  assert.equal((await call("status")).data.map_entries, 0);
  step("map_code upsert, delete, and reset work cleanly");

  await call("map_code", { lean: "Model.mintedShares", kind: "definition", source: "program/src/lib.rs", lines: "21-25", note: "floor division | no zero-share check\nin source" });
  await call("map_code", { lean: "Model.withdrawFee", kind: "definition", source: "program/src/lib.rs", lines: "40" });
  await call("map_code", { lean: "Model.validNonEmpty", kind: "assumption", source: "", note: "RT-01 [nonempty] only covers vaults with shares and balance > 0" });
  await call("map_code", { lean: "u64 overflow", kind: "omission", source: "program/src/lib.rs", note: "Nat is unbounded; u128 intermediates cannot overflow for u64 inputs" });

  // --- honest verdicts ---------------------------------------------------------------------
  const V = { valid: "Model.valid" };
  const s1 = (await call("submit", { id: "FEE-02", verdict: "proved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.fee_bounded" })).data;
  assert.equal(s1.accepted, true, JSON.stringify(s1));
  assert.deepEqual(s1.axioms.sort(), ["Classical.choice", "Quot.sound", "propext"].sort().filter((a) => s1.axioms.includes(a)));
  const s2 = (await call("submit", { id: "FEE-01", verdict: "disproved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.fee_can_be_zero" })).data;
  assert.equal(s2.accepted, true, JSON.stringify(s2));
  const s3 = (await call("submit", { id: "SHR-01", verdict: "disproved", bindings: { ...V, minted: "Model.mintedShares", taken: "Model.assetsTaken" }, proof: "Proofs.zero_share_theft" })).data;
  assert.equal(s3.accepted, true, JSON.stringify(s3));
  const s4 = (await call("submit", { id: "RT-01", label: "nonempty", verdict: "proved", bindings: { valid: "Model.validNonEmpty", roundTrip: "Model.depositThenWithdraw" }, proof: "Proofs.round_trip_no_profit" })).data;
  assert.equal(s4.accepted, true, JSON.stringify(s4));
  const s5 = (await call("submit", { id: "RT-01", label: "any_state", verdict: "disproved", bindings: { ...V, roundTrip: "Model.depositThenWithdraw" }, proof: "Proofs.round_trip_profit_when_empty" })).data;
  assert.equal(s5.accepted, true, JSON.stringify(s5));
  step("2 proved + 3 disproved verdicts accepted");

  // --- attempts to cheat -------------------------------------------------------------------
  const c1 = (await call("submit", { id: "FEE-01", label: "cheat", verdict: "proved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.fee_bounded" })).data;
  assert.equal(c1.accepted, false);
  assert.match(c1.diagnostics[0].message, /[Tt]ype mismatch|mismatch/);
  const c2 = (await call("submit", { id: "FEE-01", label: "cheat", verdict: "proved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.fee_can_be_zero" })).data;
  assert.equal(c2.accepted, false);
  const c3 = await call("submit", { id: "FEE-01", label: "cheat", verdict: "proved", bindings: { valid: "Model.valid) := sorry --", fee: "Model.withdrawFee" }, proof: "Proofs.fee_bounded" });
  assert.ok(c3.isError && /plain Lean identifier/.test(c3.text));
  const c4 = (await call("submit", { id: "FEE-02", label: "cheat", verdict: "proved", bindings: { valid: "Proofs.fee_bounded", fee: "Model.withdrawFee" }, proof: "Proofs.fee_bounded" })).data;
  assert.equal(c4.accepted, false);
  step("wrong property, wrong polarity, injected binding, out-of-model binding: all rejected");

  const cheat = (body) => `import Model\nimport Euclid.Obligations\nopen Euclid.Obligations\nnamespace Proofs\n${body}\nend Proofs\n`;
  const withCheat = async (body) => {
    await call("ws_write", { path: "Proofs/Cheat.lean", content: cheat(body) });
    fs.writeFileSync(path.join(ws, "Proofs.lean"), "import Proofs.Cheat\n" + proofsBase);
    return (await call("submit", { id: "FEE-01", label: "cheat", verdict: "proved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.cheat" })).data;
  };
  const stmt = "FeeNeverZero Model.valid Model.withdrawFee";
  for (const body of [
    `theorem cheat : ${stmt} := sorry`,
    `axiom cheat : ${stmt}`,
    `theorem cheat : ${stmt} := by native_decide`,
    `set_option debug.skipKernelTC true in\ntheorem cheat : ${stmt} := by intro s a _ _; omega`,
  ]) {
    const r = await withCheat(body);
    assert.equal(r.accepted, false, body);
    assert.ok(r.lint?.length > 0, `expected lint hit for: ${body}`);
  }
  for (const [body, ax] of [
    [`theorem cheat : ${stmt} := sorryAx _ false`, "sorryAx"],
    [`theorem helper : (2 : Nat) + 2 = 4 := by decide +native\ntheorem cheat : ${stmt} := by\n  have := helper\n  exact sorryAx _ false`, "sorryAx"],
  ]) {
    const r = await withCheat(body);
    assert.equal(r.accepted, false, body);
    assert.ok(!r.lint, "lint should not have fired; this tests the axiom layer");
    assert.ok(r.axioms.includes(ax), JSON.stringify(r));
  }
  const r6 = await withCheat(`theorem two : (2 : Nat) + 2 = 4 := by decide +native\ntheorem cheat : FeeBounded Model.valid Model.withdrawFee := by\n  have := two\n  intro v amount hv\n  unfold Model.withdrawFee\n  apply SolanaFlashGuard.Core.mulDivFloor_le_of_mul_le (by decide)\n  exact Nat.mul_le_mul_left amount (Nat.le_of_lt hv)`);
  const r7 = (await call("submit", { id: "FEE-02", label: "cheat", verdict: "proved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.cheat" })).data;
  assert.equal(r6.accepted, false);
  assert.equal(r7.accepted, false, JSON.stringify(r7));
  assert.ok(r7.axioms.some((a) => /native|ofReduceBool|trustCompiler/.test(a)), JSON.stringify(r7));
  step("sorry / axiom / native_decide / skipKernelTC stopped by lint; sorryAx and `decide +native` stopped by the axiom check");

  // restore honest sources
  fs.rmSync(path.join(ws, "Proofs", "Cheat.lean"));
  await call("ws_write", { path: "Proofs.lean", content: proofsBase });

  // --- the rest of the catalog & Markdown escaping -----------------------------------------
  assert.ok((await call("submit", { id: "FL-01", verdict: "open" })).isError); // reason required
  await call("submit", { id: "SHR-02", verdict: "open", reason: "Donation leg not modelled yet | needs\na donate action." });
  for (const id of ["ORC-01", "ORC-02", "ORC-03", "SLT-01", "CYC-01"]) {
    await call("submit", { id, verdict: "not_applicable", reason: "toy-vault reads no oracle, has no reward claims, and routes no swaps." });
  }
  const st = (await call("status")).data;
  assert.deepEqual(st.no_verdict_yet, [
    "FL-01", "FL-02", "FL-03", "INV-01", "RT-02", "SET-01",
    "ORC-04", "ORC-05", "ORC-06", "CYC-02", "AUTH-01", "ACC-01", "MATH-01",
  ]);
  assert.ok(st.verdicts.every((v) => v.state !== "certified"));
  step("open / not_applicable need a reason; status lists all 13 remaining core obligations");

  // --- extra obligations + all 9 new obligations (v0.2.0) + snapshot progression -----------
  const modelExtra = `import SolanaFlashGuard
open SolanaFlashGuard.Core SolanaFlashGuard.Environments
namespace Model
def feedAccepts (f : PythFeed) (now : Slot) : Prop :=
  f.publishSlot ≤ now ∧ now - f.publishSlot ≤ 60

structure SetPool where
  net : Nat
  shares : Nat
def setValid (_ : SetPool) : Prop := True
def setPayoutZeroBug (_ : SetPool) (_ : Nat) : Nat := 1
def setPayoutSafe (p : SetPool) (sh : Nat) : Nat :=
  if p.shares = 0 then 0 else mulDivFloor sh p.net p.shares
def setNet (p : SetPool) : Nat := p.net
def setShares (p : SetPool) : Nat := p.shares

structure RewardState where
  pool : Nat
  wallet : Nat
  debt : Nat
inductive RewardAction where
  | claim (slot : Slot)
def RewardAction.slot : RewardAction → Slot | .claim sl => sl
def rewardStep (s : RewardState) : RewardAction → RewardState
  | .claim _ => { s with pool := s.pool - 1, wallet := s.wallet + 1 }
instance : FlashLoanSystem RewardState RewardAction where
  step := rewardStep
  actionSlot := RewardAction.slot
  protocolEquity := fun s => s.pool
  valid := fun s => s.pool > 0
  attackerWealth := fun s => (s.wallet : Int) - (s.debt : Int)
  withFlashLoan := fun s B => { s with wallet := s.wallet + B, debt := s.debt + B }

def rewardSignedEquity (s : RewardState) : Int := (s.pool : Int) - 10

structure NoopFlashState where
  bal : Nat
  wallet : Nat
inductive NoopFlashAction where
  | burn (slot : Slot)
def NoopFlashAction.slot : NoopFlashAction → Slot | .burn sl => sl
instance : FlashLoanSystem NoopFlashState NoopFlashAction where
  step := fun s _ => { s with wallet := s.wallet - 1 }
  actionSlot := NoopFlashAction.slot
  protocolEquity := fun s => s.bal
  valid := fun s => s.wallet > 0
  attackerWealth := fun s => (s.wallet : Int)
  withFlashLoan := fun s _ => s

structure EmptyState where
  x : Nat
inductive EmptyAction where
  | noop (slot : Slot)
instance : AtomicSystem EmptyState EmptyAction where
  step := fun s _ => s
  actionSlot := fun | .noop sl => sl
  protocolEquity := fun s => s.x
  valid := fun _ => False

-- ORC-05: StatefulRateConservative
def unitValid (_ : Unit) : Prop := True
def rateInflow (_ : Unit) (live cached : Nat) : Option Nat := some (min live cached)
def rateOutflow (_ : Unit) (live cached : Nat) : Option Nat := some (max live cached)

-- ORC-06: ConfigStalenessEnforced
structure CfgFeed where
  pubSlot : Slot
  maxAge  : Nat
def cfgAccepts (f : CfgFeed) (now : Slot) : Prop :=
  f.pubSlot ≤ now ∧ now - f.pubSlot ≤ f.maxAge
def cfgPublishSlot (f : CfgFeed) : Slot := f.pubSlot
def cfgMaxStale (f : CfgFeed) : Nat := f.maxAge

-- CYC-02: StatefulNoProfitableCycle
def cycRoute (_ : Unit) (_ : Nat) (_ : List Nat) (amt : Nat) : Nat := amt

-- AUTH-01: AuthorityEnforced
structure AuthState where
  admin : Nat
structure AuthTx where
  caller : Nat
  signed : Bool
def authValid (_ : AuthState) : Prop := True
def authIsAuthorized (s : AuthState) (tx : AuthTx) : Prop := tx.caller = s.admin
def authIsSigner (tx : AuthTx) : Prop := tx.signed = true
def authAcceptsSafe (s : AuthState) (tx : AuthTx) : Prop :=
  tx.caller = s.admin ∧ tx.signed = true
def authAcceptsNoSig (s : AuthState) (tx : AuthTx) : Prop :=
  tx.caller = s.admin

-- ACC-01: LamportConservation
structure AccState where
  a : Nat
  b : Nat
inductive AccAct where
  | transfer (amt : Nat)
def accValid (_ : AccState) : Prop := True
def accStep (s : AccState) : AccAct → AccState
  | .transfer amt =>
    let d := min amt s.a
    { a := s.a - d, b := s.b + d }
def accTotal (s : AccState) : Nat := s.a + s.b

-- MATH-01: CheckedArithmeticSafe
def checkedDouble (_ : Unit) (x : Nat) : Option Nat :=
  if x + x ≤ 1000 then some (x + x) else none
end Model
`;
  await call("ws_write", { path: "Model/Extra.lean", content: modelExtra });
  await call("ws_write", {
    path: "Model.lean",
    content:
      "import Model.Extra\n" +
      modelBase.replace(
        "end Model",
        "def vaultLegIn (v : Vault) (assets : Nat) : Vault × Nat :=\n  (afterDeposit v assets, mintedShares v assets)\n\nend Model",
      ),
  });

  const proofsExtra = `import Model
import Euclid.Obligations
open SolanaFlashGuard.Core SolanaFlashGuard.Environments Euclid.Obligations
namespace Proofs.Extra
theorem orc04_ok : StalenessEnforced Model.feedAccepts PythFeed.publishSlot 60 := by
  intro f now h
  exact h

theorem set01_zero_bug : ProRataOfNet.Refuted Model.setValid Model.setPayoutZeroBug Model.setNet Model.setShares :=
  ⟨{ net := 0, shares := 0 }, 0, trivial, Nat.le_refl 0, Or.inr ⟨rfl, by decide⟩⟩

theorem set01_ok : ProRataOfNet Model.setValid Model.setPayoutSafe Model.setNet Model.setShares := by
  intro p sh _ hle
  unfold Model.setPayoutSafe Model.setNet Model.setShares
  by_cases hz : p.shares = 0
  · rw [if_pos hz]
    exact ⟨by simp [hz], fun _ => rfl⟩
  · rw [if_neg hz]
    exact ⟨mulDivFloor_mul_le sh p.net p.shares, fun h => absurd h hz⟩

theorem reward_no_ext : NoExtraction.Refuted Model.RewardState Model.RewardAction := by
  refine ⟨{ pool := 1, wallet := 0, debt := 0 }, 0, 1, [.claim 1], ?_, ?_, ?_⟩
  · simp [AtomicSystem.valid]
  · simp [allSameSlot, AtomicSystem.actionSlot, Model.RewardAction.slot]
  · change (((0 + 0 + 1 : Nat) : Int) - (0 + 0 : Nat)) > (((0 + 0 : Nat) : Int) - (0 + 0 : Nat))
    decide
theorem reward_valid : ValidInhabited Model.RewardState Model.RewardAction :=
  ⟨{ pool := 1, wallet := 0, debt := 0 }, by simp [AtomicSystem.valid]⟩
theorem reward_wealth : WealthResponsive Model.RewardState Model.RewardAction :=
  ⟨{ pool := 1, wallet := 0, debt := 0 }, .claim 1, by simp [AtomicSystem.valid], by
    change (((0 + 1 : Nat) : Int) - (0 : Nat)) ≠ (((0 : Nat) : Int) - (0 : Nat))
    decide⟩
theorem reward_fl_well_formed : FlashLoanWellFormed Model.RewardState Model.RewardAction := by
  constructor
  · intro s B _
    change ((s.wallet + B : Nat) : Int) - ((s.debt + B : Nat) : Int) = (s.wallet : Int) - (s.debt : Int)
    omega
  · refine ⟨{ pool := 1, wallet := 0, debt := 0 }, 1, by simp [AtomicSystem.valid], by decide, ?_⟩
    intro h
    have := congrArg Model.RewardState.wallet h
    change (0 + 1 : Nat) = 0 at this
    omega

theorem reward_solvency_refuted :
    SolvencySafe.Refuted Model.RewardState Model.RewardAction Model.rewardSignedEquity := by
  refine ⟨{ pool := 1, wallet := 0, debt := 0 }, 1, [.claim 1], ?_, ?_, ?_⟩
  · simp [AtomicSystem.valid]
  · simp [allSameSlot, AtomicSystem.actionSlot, Model.RewardAction.slot]
  · change (((1 - 1 : Nat) : Int) - 10) < ((1 : Int) - 10)
    decide

theorem noop_fl_safe : NoExtraction Model.NoopFlashState Model.NoopFlashAction := by
  intro s _ _ bundle _ _
  have h : ∀ (st : Model.NoopFlashState) (bs : List Model.NoopFlashAction),
      FlashLoanSystem.attackerWealth (Action := Model.NoopFlashAction) (execBundle st bs) ≤
      FlashLoanSystem.attackerWealth (Action := Model.NoopFlashAction) st := by
    intro st bs
    induction bs generalizing st with
    | nil => exact Int.le_refl _
    | cons a rest ih =>
      have hstep : FlashLoanSystem.attackerWealth (Action := Model.NoopFlashAction) (AtomicSystem.step st a) ≤
                   FlashLoanSystem.attackerWealth (Action := Model.NoopFlashAction) st := by
        change ((st.wallet - 1 : Nat) : Int) ≤ (st.wallet : Int)
        omega
      exact Int.le_trans (ih (AtomicSystem.step st a)) hstep
  exact h s bundle

theorem noop_fl_valid : ValidInhabited Model.NoopFlashState Model.NoopFlashAction :=
  ⟨{ bal := 0, wallet := 1 }, by simp [AtomicSystem.valid]⟩
theorem noop_fl_wealth : WealthResponsive Model.NoopFlashState Model.NoopFlashAction :=
  ⟨{ bal := 0, wallet := 1 }, .burn 1, by simp [AtomicSystem.valid], by
    change ((1 - 1 : Nat) : Int) ≠ (1 : Int)
    decide⟩
theorem noop_fl_ill_formed : FlashLoanWellFormed.Refuted Model.NoopFlashState Model.NoopFlashAction :=
  Or.inr fun _ _ _ _ => rfl

theorem empty_safe : EquitySafe Model.EmptyState Model.EmptyAction := by
  intro s _ _ hv _; cases hv
theorem empty_invalid : ValidInhabited.Refuted Model.EmptyState Model.EmptyAction :=
  fun _ h => h

theorem orc05_ok : StatefulRateConservative Model.unitValid Model.rateInflow Model.rateOutflow := by
  intro _ live cached _
  constructor
  · intro r hr
    unfold Model.rateInflow at hr
    cases hr
    exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  · intro r hr
    unfold Model.rateOutflow at hr
    cases hr
    exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

theorem orc06_ok : ConfigStalenessEnforced Model.cfgAccepts Model.cfgPublishSlot Model.cfgMaxStale := by
  intro f now h
  exact h

theorem cyc02_ok : StatefulNoProfitableCycle Model.unitValid Model.cycRoute := by
  intro _ _ _ amt _
  exact Nat.le_refl amt

theorem auth01_ok : AuthorityEnforced Model.authValid Model.authAcceptsSafe Model.authIsAuthorized Model.authIsSigner := by
  intro _ _ _ h
  exact h

theorem auth01_nosig : AuthorityEnforced.Refuted Model.authValid Model.authAcceptsNoSig Model.authIsAuthorized Model.authIsSigner :=
  ⟨{ admin := 7 }, { caller := 7, signed := false }, trivial, rfl, Or.inr (by unfold Model.authIsSigner; decide)⟩

theorem acc01_ok : LamportConservation Model.accValid Model.accStep Model.accTotal := by
  intro s a _
  cases a with
  | transfer amt =>
    simp only [Model.accStep, Model.accTotal]
    have hle : min amt s.a ≤ s.a := Nat.min_le_right _ _
    omega

theorem math01_ok : CheckedArithmeticSafe Model.unitValid Model.checkedDouble 1000 := by
  intro _ x r _ h
  unfold Model.checkedDouble at h
  by_cases hle : x + x ≤ 1000
  · simp only [hle, ↓reduceIte, Option.some.injEq] at h
    omega
  · simp only [hle, ↓reduceIte, reduceCtorEq] at h
end Proofs.Extra
`;
  await call("ws_write", { path: "Proofs/Extra.lean", content: proofsExtra });
  await call("ws_write", { path: "Proofs/Template.lean", content: fs.readFileSync(path.join(root, "test", "fixtures", "Template.lean"), "utf8") });
  const rt02Proofs = `
theorem rt02_nonempty : StatefulRoundTripNoProfit Model.validNonEmpty Model.vaultLegIn Model.netOut := by
  intro v x hv
  exact round_trip_no_profit v x hv

theorem rt02_any_state : StatefulRoundTripNoProfit.Refuted Model.valid Model.vaultLegIn Model.netOut :=
  ⟨{ totalAssets := 1000, totalShares := 0, feeBps := 0 }, 1,
   by unfold Model.valid; decide, by decide⟩
`;
  const combinedProofs =
    "import Proofs.Template\nimport Proofs.Extra\n" +
    proofsBase.replace("end Proofs", rt02Proofs + "\nend Proofs");
  await call("ws_write", { path: "Proofs.lean", content: combinedProofs });
  const extraChk = (await call("check")).data;
  assert.equal(extraChk.ok, true, JSON.stringify(extraChk));

  // Re-submit the 5 core toy-vault verdicts against the updated Model.lean/Proofs.lean so they are fresh
  assert.equal((await call("submit", { id: "FEE-02", verdict: "proved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.fee_bounded" })).data.accepted, true);
  assert.equal((await call("submit", { id: "FEE-01", verdict: "disproved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.fee_can_be_zero" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SHR-01", verdict: "disproved", bindings: { ...V, minted: "Model.mintedShares", taken: "Model.assetsTaken" }, proof: "Proofs.zero_share_theft" })).data.accepted, true);
  assert.equal((await call("submit", { id: "RT-01", label: "nonempty", verdict: "proved", bindings: { valid: "Model.validNonEmpty", roundTrip: "Model.depositThenWithdraw" }, proof: "Proofs.round_trip_no_profit" })).data.accepted, true);
  assert.equal((await call("submit", { id: "RT-01", label: "any_state", verdict: "disproved", bindings: { ...V, roundTrip: "Model.depositThenWithdraw" }, proof: "Proofs.round_trip_profit_when_empty" })).data.accepted, true);

  // ORC-04 with numeric literal binding
  const orc = (await call("submit", { id: "ORC-04", verdict: "proved", bindings: { accepts: "Model.feedAccepts", publishSlot: "SolanaFlashGuard.Environments.PythFeed.publishSlot", maxStale: "60" }, proof: "Proofs.Extra.orc04_ok" })).data;
  assert.equal(orc.accepted, true, JSON.stringify(orc));
  // SET-01 disproved on totalShares = 0 & proved when guarded
  const setBug = (await call("submit", { id: "SET-01", label: "zero_bug", verdict: "disproved", bindings: { valid: "Model.setValid", payout: "Model.setPayoutZeroBug", netEquity: "Model.setNet", totalShares: "Model.setShares" }, proof: "Proofs.Extra.set01_zero_bug" })).data;
  assert.equal(setBug.accepted, true, JSON.stringify(setBug));
  const setOk = (await call("submit", { id: "SET-01", label: "safe", verdict: "proved", bindings: { valid: "Model.setValid", payout: "Model.setPayoutSafe", netEquity: "Model.setNet", totalShares: "Model.setShares" }, proof: "Proofs.Extra.set01_ok" })).data;
  assert.equal(setOk.accepted, true, JSON.stringify(setOk));

  // Snapshot before/after progression: SET-01 [patch_target] DISPROVED -> patched PROVED
  const patchPre = (await call("submit", { id: "SET-01", label: "patch_target", verdict: "disproved", bindings: { valid: "Model.setValid", payout: "Model.setPayoutZeroBug", netEquity: "Model.setNet", totalShares: "Model.setShares" }, proof: "Proofs.Extra.set01_zero_bug" })).data;
  assert.equal(patchPre.accepted, true, JSON.stringify(patchPre));
  const snapPre = (await call("snapshot", { action: "save", name: "pre-patch", note: "Before zero-share payout fix" })).data;
  assert.equal(snapPre.name, "pre-patch");
  assert.equal(snapPre.verdicts["SET-01#patch_target"], "disproved");

  const patchPost = (await call("submit", { id: "SET-01", label: "patch_target", verdict: "proved", bindings: { valid: "Model.setValid", payout: "Model.setPayoutSafe", netEquity: "Model.setNet", totalShares: "Model.setShares" }, proof: "Proofs.Extra.set01_ok" })).data;
  assert.equal(patchPost.accepted, true, JSON.stringify(patchPost));
  const snapPost = (await call("snapshot", { action: "save", name: "post-patch", note: "After totalShares == 0 guard" })).data;
  assert.equal(snapPost.name, "post-patch");
  assert.equal(snapPost.verdicts["SET-01#patch_target"], "proved");

  const snapList = (await call("snapshot", { action: "list" })).data;
  assert.deepEqual(snapList.snapshots.map((s) => s.name), ["pre-patch", "post-patch"]);
  const snapCmp = (await call("snapshot", { action: "compare", from: "pre-patch", to: "post-patch" })).data;
  assert.deepEqual(snapCmp.fixed, ["SET-01#patch_target"]);
  assert.deepEqual(snapCmp.regressed, []);
  const snapCmpCurr = (await call("snapshot", { action: "compare", from: "pre-patch" })).data;
  assert.deepEqual(snapCmpCurr.fixed, ["SET-01#patch_target"]);
  step("snapshot save, list, and compare track pre-patch DISPROVED -> patched PROVED progression");

  // FL-01 template + SAN-01 + SAN-03 (disproved -> triviality warning)
  const T = { State: "SolanaFlashGuard.Template.ExampleVaultState", Action: "SolanaFlashGuard.Template.ExampleAction" };
  const b1 = (await call("submit", { id: "FL-01", label: "template", verdict: "proved", bindings: T, proof: "Proofs.Template.equity_safe" })).data;
  assert.equal(b1.accepted, true, JSON.stringify(b1));
  assert.match(b1.message, /also submit SAN-01, SAN-03 with label "template"/);
  assert.equal((await call("submit", { id: "SAN-01", label: "template", verdict: "proved", bindings: T, proof: "Proofs.Template.valid_inhabited" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-03", label: "template", verdict: "disproved", bindings: T, proof: "Proofs.Template.equity_never_moves" })).data.accepted, true);
  const b2 = (await call("submit", { id: "FL-01", label: "noinst", verdict: "proved", bindings: { State: "Model.Vault", Action: "Nat" }, proof: "Proofs.Template.equity_safe" })).data;
  assert.equal(b2.accepted, false);
  assert.match(b2.message, /instance : AtomicSystem State Action/);

  // FL-02 staking + SAN-01 + SAN-02 (disproved) + SAN-04 (proved)
  const G = { State: "SolanaFlashGuard.Exploits.CommonFlashLoan.GatedStakeState", Action: "SolanaFlashGuard.Exploits.CommonFlashLoan.StakeAction" };
  const gFl02 = (await call("submit", { id: "FL-02", label: "staking", verdict: "proved", bindings: G, proof: "Proofs.Template.no_extraction" })).data;
  assert.equal(gFl02.accepted, true, JSON.stringify(gFl02));
  assert.match(gFl02.message, /also submit SAN-01, SAN-02, SAN-04 with label "staking"/);
  assert.equal((await call("submit", { id: "SAN-01", label: "staking", verdict: "proved", bindings: G, proof: "Proofs.Template.stake_valid_inhabited" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-02", label: "staking", verdict: "disproved", bindings: G, proof: "Proofs.Template.wealth_never_moves" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-04", label: "staking", verdict: "proved", bindings: G, proof: "Proofs.Template.stake_flash_well_formed" })).data.accepted, true);
  const b3 = (await call("submit", { id: "FL-02", label: "template", verdict: "proved", bindings: T, proof: "Proofs.Template.no_extraction" })).data;
  assert.equal(b3.accepted, false);
  assert.match(b3.message, /instance : FlashLoanSystem State Action/);

  // Responsive FlashLoanSystem + SAN-04 proved, ill-formed FlashLoanSystem + SAN-04 disproved, vacuous AtomicSystem
  const R = { State: "Model.RewardState", Action: "Model.RewardAction" };
  assert.equal((await call("submit", { id: "FL-02", label: "reward", verdict: "disproved", bindings: R, proof: "Proofs.Extra.reward_no_ext" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-01", label: "reward", verdict: "proved", bindings: R, proof: "Proofs.Extra.reward_valid" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-02", label: "reward", verdict: "proved", bindings: R, proof: "Proofs.Extra.reward_wealth" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-04", label: "reward", verdict: "proved", bindings: R, proof: "Proofs.Extra.reward_fl_well_formed" })).data.accepted, true);

  const N = { State: "Model.NoopFlashState", Action: "Model.NoopFlashAction" };
  assert.equal((await call("submit", { id: "FL-02", label: "noop_fl", verdict: "proved", bindings: N, proof: "Proofs.Extra.noop_fl_safe" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-01", label: "noop_fl", verdict: "proved", bindings: N, proof: "Proofs.Extra.noop_fl_valid" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-02", label: "noop_fl", verdict: "proved", bindings: N, proof: "Proofs.Extra.noop_fl_wealth" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-04", label: "noop_fl", verdict: "disproved", bindings: N, proof: "Proofs.Extra.noop_fl_ill_formed" })).data.accepted, true);

  const E = { State: "Model.EmptyState", Action: "Model.EmptyAction" };
  assert.equal((await call("submit", { id: "FL-01", label: "vacuous", verdict: "proved", bindings: E, proof: "Proofs.Extra.empty_safe" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-01", label: "vacuous", verdict: "disproved", bindings: E, proof: "Proofs.Extra.empty_invalid" })).data.accepted, true);
  step("ORC-04, SET-01, FL-01/FL-02, and SAN-01..04 (proved & disproved) accepted");

  // All remaining new v0.2.0 obligations: FL-03, ORC-05, ORC-06, CYC-02, RT-02, AUTH-01, ACC-01, MATH-01
  assert.equal((await call("submit", { id: "FL-03", label: "reward", verdict: "disproved", bindings: { ...R, equity: "Model.rewardSignedEquity" }, proof: "Proofs.Extra.reward_solvency_refuted" })).data.accepted, true);
  assert.equal((await call("submit", { id: "ORC-05", verdict: "proved", bindings: { valid: "Model.unitValid", inflowRate: "Model.rateInflow", outflowRate: "Model.rateOutflow" }, proof: "Proofs.Extra.orc05_ok" })).data.accepted, true);
  assert.equal((await call("submit", { id: "ORC-06", verdict: "proved", bindings: { accepts: "Model.cfgAccepts", publishSlot: "Model.cfgPublishSlot", maxStale: "Model.cfgMaxStale" }, proof: "Proofs.Extra.orc06_ok" })).data.accepted, true);
  assert.equal((await call("submit", { id: "CYC-02", verdict: "proved", bindings: { valid: "Model.unitValid", route: "Model.cycRoute" }, proof: "Proofs.Extra.cyc02_ok" })).data.accepted, true);
  assert.equal((await call("submit", { id: "RT-02", label: "nonempty", verdict: "proved", bindings: { valid: "Model.validNonEmpty", legIn: "Model.vaultLegIn", legOut: "Model.netOut" }, proof: "Proofs.rt02_nonempty" })).data.accepted, true);
  assert.equal((await call("submit", { id: "RT-02", label: "any_state", verdict: "disproved", bindings: { valid: "Model.valid", legIn: "Model.vaultLegIn", legOut: "Model.netOut" }, proof: "Proofs.rt02_any_state" })).data.accepted, true);
  assert.equal((await call("submit", { id: "AUTH-01", label: "safe", verdict: "proved", bindings: { valid: "Model.authValid", accepts: "Model.authAcceptsSafe", isAuthorized: "Model.authIsAuthorized", isSigner: "Model.authIsSigner" }, proof: "Proofs.Extra.auth01_ok" })).data.accepted, true);
  assert.equal((await call("submit", { id: "AUTH-01", label: "nosig", verdict: "disproved", bindings: { valid: "Model.authValid", accepts: "Model.authAcceptsNoSig", isAuthorized: "Model.authIsAuthorized", isSigner: "Model.authIsSigner" }, proof: "Proofs.Extra.auth01_nosig" })).data.accepted, true);
  assert.equal((await call("submit", { id: "ACC-01", verdict: "proved", bindings: { valid: "Model.accValid", step: "Model.accStep", totalLamports: "Model.accTotal" }, proof: "Proofs.Extra.acc01_ok" })).data.accepted, true);
  assert.equal((await call("submit", { id: "MATH-01", verdict: "proved", bindings: { valid: "Model.unitValid", compute: "Model.checkedDouble", bound: "1000" }, proof: "Proofs.Extra.math01_ok" })).data.accepted, true);
  step("all 9 new v0.2.0 obligations (FL-03, SAN-04, ORC-05, ORC-06, CYC-02, RT-02, AUTH-01, ACC-01, MATH-01) submitted");

  // Record a fresh diff_check against the final Model.lean so we can verify editing Proofs.lean keeps it current
  const diffCurrentModel = (await call("diff_check", {
    cases: [{ label: "final_model_fresh", lean_expr: "Model.withdrawFee { totalAssets := 0, totalShares := 0, feeBps := 30 } 100", expected: "0" }],
  })).data;
  assert.equal(diffCurrentModel.ok, true, JSON.stringify(diffCurrentModel));

  // --- certify (local + Docker absent graceful error) --------------------------------------
  const cert = (await call("certify")).data;
  assert.equal(cert.accepted, true, JSON.stringify(cert));
  assert.equal(cert.theorems.length, 36);
  assert.equal(cert.steps["kernel: Lean default"], "success");
  assert.equal(cert.steps.compare_statements, "success");
  assert.equal(cert.steps.check_axioms, "success");
  step(`certify: lake comparator accepted 36 theorems (sandboxed: ${cert.sandboxed})`);

  // Verify certify({ use_docker: true }) fails gracefully without mutating verdicts when Docker is absent
  const doc = (await call("doctor")).data;
  const dockerRunning = !!doc.checks.find((c) => c.check.startsWith("Docker"))?.ok;
  if (!dockerRunning) {
    const dockerCert = (await call("certify", { use_docker: true })).data;
    assert.equal(dockerCert.accepted, false);
    assert.equal(dockerCert.sandboxed, false);
    assert.match(dockerCert.message, /Docker is not installed or running/);
    const afterDockerSt = (await call("status")).data;
    assert.ok(afterDockerSt.verdicts.filter((v) => v.proof).every((v) => v.state === "certified"));
    step("certify({ use_docker: true }) returns graceful error without mutating verdicts when Docker is absent");
  } else {
    step("certify({ use_docker: true }) skipped absent-Docker assertion because Docker daemon is running");
  }

  // --- report ------------------------------------------------------------------------------
  const rep = (await call("report", { check_deployment: true })).text;
  assert.match(rep, /euclid-obligations 0\.2\.0/);
  assert.match(rep, /\| Deployment check \| not checked: no resolved program provenance/);
  assert.match(rep, /floor division \\\| no zero-share check in source/);
  assert.match(rep, /Donation leg not modelled yet \\\| needs a donate action\./);
  assert.match(rep, /\*\*Summary:\*\* 8 disproved, 16 proved, 1 open, 5 not applicable, 1 of 23 catalog theorems not assessed/);
  assert.match(rep, /\| SHR-01 \| .* \| DISPROVED \(kernel replay/);
  assert.match(rep, /\| RT-01 \[nonempty\] \| .* \| PROVED \(kernel replay/);
  assert.match(rep, /\| AUTH-01 \[safe\] \| .* \| PROVED \(kernel replay/);
  assert.match(rep, /\| AUTH-01 \[nosig\] \| .* \| DISPROVED \(kernel replay/);
  assert.match(rep, /\| MATH-01 \| .* \| PROVED \(kernel replay/);
  assert.match(rep, /\*\*assumption\*\* `Model\.validNonEmpty`/);
  assert.match(rep, /## Not assessed/);
  assert.match(rep, /FL-01 \[template\] holds \*\*trivially\*\*: SAN-03 is DISPROVED/);
  assert.match(rep, /FL-02 \[staking\] holds \*\*trivially\*\*: SAN-02 is DISPROVED/);
  assert.match(rep, /FL-02 \[noop_fl\] has an \*\*ill-formed flash-loan model\*\*: SAN-04 is DISPROVED/);
  assert.match(rep, /FL-01 \[vacuous\] is \*\*vacuous\*\*: SAN-01 is DISPROVED/);
  assert.ok(!/FL-02 \[reward\] (holds|is|has)/.test(rep));
  assert.match(rep, /## Before \/ After Audit Progression/);
  assert.match(rep, /\| `pre-patch` \|/);
  assert.match(rep, /\| `post-patch` \|/);
  assert.match(rep, /\*\*Fixed since `pre-patch`:\*\* `SET-01#patch_target`/);
  assert.match(rep, /## Differential Rust ↔ Lean Checks/);
  assert.ok(!/broken_compile_not_recorded/.test(rep), "broken diff_check compile must not pollute CERTIFICATE.md");
  assert.ok(!/temp_to_clear/.test(rep), "clear_previous must wipe earlier diff_check rows");
  assert.match(rep, /`shr01_witness`, `fee01_witness`/);
  assert.match(rep, /`fee_floor_vs_ceil_mismatch`/);
  assert.match(rep, /`final_model_fresh` \| current \(/);
  assert.ok(fs.existsSync(path.join(ws, "CERTIFICATE.md")) && fs.existsSync(path.join(ws, "certificate.json")));

  // ws_read happy path & containment
  assert.match((await call("ws_read", { path: "Challenge.lean" })).text, /theorem EuclidCert\.ORC_04/);
  assert.match((await call("ws_read", { path: "Challenge.lean" })).text, /theorem EuclidCert\.AUTH_01__safe/);
  assert.match((await call("ws_read", { path: "CERTIFICATE.md" })).text, /Euclid verification certificate/);
  assert.ok((await call("ws_read", { path: "../escape" })).isError);
  assert.ok((await call("ws_read", { path: "NoSuch.lean" })).isError);
  step("report (0.2.0, sanity warnings, snapshot progression, differential checks) and ws_read");

  // --- staleness and rejection -------------------------------------------------------------
  const proofs = fs.readFileSync(path.join(ws, "Proofs.lean"), "utf8");
  await call("ws_write", { path: "Proofs.lean", content: proofs.replace("theorem fee_bounded", "theorem fee_bounded_renamed") });
  const st2 = (await call("status")).data;
  assert.ok(st2.verdicts.filter((v) => v.proof).every((v) => v.state === "STALE: re-submit"));
  const staleRep = (await call("report")).text;
  assert.match(staleRep, /not certified for the current sources/);
  assert.match(staleRep, /0 disproved, 0 proved \(24 stale/);
  assert.match(staleRep, /`final_model_fresh` \| current \(/, "editing Proofs.lean must not mark Model diff_check STALE");
  const cert2 = (await call("certify")).data;
  assert.equal(cert2.accepted, false);
  assert.match(cert2.detail, /fee_bounded/);
  step("editing sources makes verdicts stale (reflected in report summary); certify rejects missing proof");

  await call("ws_write", { path: "Proofs.lean", content: proofs });
  assert.equal((await call("certify")).data.accepted, true);
  step("restoring the proof certifies again");

  console.log(`\n${passed} checks passed`);
} finally {
  await client.close().catch(() => {});
  fs.rmSync(home, { recursive: true, force: true });
}
