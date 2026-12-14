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
  // --- discovery ---------------------------------------------------------------------------
  const tools = (await client.listTools()).tools.map((t) => t.name).sort();
  assert.deepEqual(tools, ["catalog", "certify", "check", "doctor", "guide", "library", "map_code", "report", "resolve_program", "status", "submit", "theorem", "workspace_init", "ws_read", "ws_write"]);
  assert.equal((await client.listPrompts()).prompts[0].name, "verify-solana-program");
  const promptRes = await client.getPrompt({
    name: "verify-solana-program",
    arguments: { program: "ToyVau1t11111111111111111111111111111111111" },
  });
  assert.match(promptRes.messages[0].content.text, /Call `guide`.*resolve_program.*certify/s);
  step("15 tools and the prompt are listed and retrievable");

  assert.match((await call("guide")).text, /Refute first/);
  assert.match((await call("guide", { section: 5 })).text, /^## 5\. What the judge rejects/);
  assert.ok((await call("guide", { section: 99 })).isError);
  const cat = (await call("catalog")).data;
  assert.equal(cat.length, 18);
  assert.equal((await call("catalog", { group: "sanity" })).data.length, 3);
  step("guide, catalog, and group filter");

  const thmNoBind = (await call("theorem", { id: "ORC-04" })).data;
  assert.match(thmNoBind.property, /def StalenessEnforced/);
  assert.equal(thmNoBind.your_theorem_types, undefined);
  assert.ok((await call("theorem", { id: "NOPE-99" })).isError);
  const thm = (await call("theorem", { id: "RT-01", bindings: { valid: "Model.validNonEmpty", roundTrip: "Model.depositThenWithdraw" } })).data;
  assert.match(thm.property, /def RoundTripNoProfit/);
  assert.match(thm.refutation_form, /∃ \(s : S\) \(x : Nat\), valid s ∧ roundTrip s x > x/);
  assert.equal(thm.your_theorem_types.to_prove, "Euclid.Obligations.RoundTripNoProfit Model.validNonEmpty Model.depositThenWithdraw");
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

  // --- workspace ---------------------------------------------------------------------------
  const init = await call("workspace_init", { name: "toy-vault", target_path: path.join(example, "program"), target_commit: "example" });
  assert.ok(!init.isError, init.text);
  const ws = path.join(home, "toy-vault");
  assert.ok(fs.existsSync(path.join(ws, "lake-manifest.json")));
  assert.ok((await call("status", { workspace: "../escape" })).isError);
  assert.ok((await call("status", { workspace: "." })).isError);
  assert.equal((await call("status", { workspace: "" })).data.workspace, ws);
  step("workspace_init builds the library and resolveWs enforces workspace containment");

  assert.ok((await call("ws_write", { path: "lakefile.toml", content: "x" })).isError);
  assert.ok((await call("ws_write", { path: "../escape.lean", content: "x" })).isError);
  const initCtor = await call("ws_write", { path: "Model/Ix.lean", content: "inductive Model.Ix where\n  | initialize (n : Nat)\n  | deposit (n : Nat)\ndef Model.f : Model.Ix → Nat\n  | .initialize n => n\n  | .deposit n => n\n" });
  assert.ok(!/Lint findings/.test(initCtor.text), initCtor.text);
  assert.match((await call("ws_write", { path: "Model/Ix.lean", content: "initialize foo : Nat ← pure 1\n" })).text, /forbidden token `initialize`/);
  // char literal containing `"` must not blind lint for subsequent tokens
  const charCheat = await call("ws_write", { path: "Model/Ix.lean", content: "def Model.q : Char := '\"'\n#eval 1\n" });
  assert.match(charCheat.text, /forbidden command `#eval`/);
  fs.rmSync(path.join(home, "toy-vault", "Model"), { recursive: true });

  await call("ws_write", { path: "Model.lean", content: fs.readFileSync(path.join(example, "lean", "Model.lean"), "utf8") });
  await call("ws_write", { path: "Proofs.lean", content: fs.readFileSync(path.join(example, "lean", "Proofs.lean"), "utf8") });
  const chk = (await call("check")).data;
  assert.equal(chk.ok, true, JSON.stringify(chk));
  step("ws_write is confined to Model*/Proofs*, char literal lint works, and check compiles both");

  // `check` allows `sorry` for incremental debugging and returns Lean warning + unfinished lint hit
  await call("ws_write", { path: "Proofs/Sorry.lean", content: "import Model\ntheorem Proofs.wip (n : Nat) : n = n := sorry\n" });
  const sorryChk = (await call("check", { path: "Proofs/Sorry.lean" })).data;
  assert.equal(sorryChk.ok, true, JSON.stringify(sorryChk));
  assert.equal(sorryChk["Proofs/Sorry.lean"].ok, true);
  assert.ok(sorryChk.lint.some((h) => h.unfinished && /sorry/.test(h.rule)));
  assert.ok(sorryChk["Proofs/Sorry.lean"].diagnostics.some((d) => /declaration uses [`']sorry[`']/.test(d.message)));
  fs.rmSync(path.join(ws, "Proofs", "Sorry.lean"));
  step("check allows sorry warnings for incremental debugging");

  // a broken proof comes back with position and goal
  await call("ws_write", { path: "Proofs/Broken.lean", content: "import Model\ntheorem Proofs.broken (n : Nat) : n + 1 > n + 2 := by\n  omega\n" });
  const broken = (await call("check", { path: "Proofs/Broken.lean" })).data;
  assert.equal(broken.ok, false);
  assert.equal(broken["Proofs/Broken.lean"].diagnostics[0].line, 3);
  assert.match(broken["Proofs/Broken.lean"].diagnostics[0].message, /omega could not prove the goal/);
  fs.rmSync(path.join(ws, "Proofs", "Broken.lean"));
  step("check reports a failing tactic with its line and message");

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
    const src = fs.readFileSync(path.join(example, "lean", "Proofs.lean"), "utf8");
    fs.writeFileSync(path.join(ws, "Proofs.lean"), "import Proofs.Cheat\n" + src);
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
  await call("ws_write", { path: "Proofs.lean", content: fs.readFileSync(path.join(example, "lean", "Proofs.lean"), "utf8") });

  // --- the rest of the catalog & Markdown escaping -----------------------------------------
  assert.ok((await call("submit", { id: "FL-01", verdict: "open" })).isError); // reason required
  await call("submit", { id: "SHR-02", verdict: "open", reason: "Donation leg not modelled yet | needs\na donate action." });
  for (const id of ["ORC-01", "ORC-02", "ORC-03", "SLT-01", "CYC-01"]) {
    await call("submit", { id, verdict: "not_applicable", reason: "toy-vault reads no oracle, has no reward claims, and routes no swaps." });
  }
  const st = (await call("status")).data;
  assert.deepEqual(st.no_verdict_yet, ["FL-01", "FL-02", "INV-01", "SET-01", "ORC-04"]);
  assert.ok(st.verdicts.every((v) => v.state !== "certified"));
  step("open / not_applicable need a reason; status lists what is left");

  // --- extra obligations: ORC-04 (Nat binding), SET-01 (totalShares=0), FL-01/FL-02 + SAN-01..03 ---
  const modelBase = fs.readFileSync(path.join(example, "lean", "Model.lean"), "utf8");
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

structure EmptyState where
  x : Nat
inductive EmptyAction where
  | noop (slot : Slot)
instance : AtomicSystem EmptyState EmptyAction where
  step := fun s _ => s
  actionSlot := fun | .noop sl => sl
  protocolEquity := fun s => s.x
  valid := fun _ => False
end Model
`;
  await call("ws_write", { path: "Model/Extra.lean", content: modelExtra });
  await call("ws_write", { path: "Model.lean", content: "import Model.Extra\n" + modelBase });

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
  · change (1 : Nat) > 0; decide
  · intro x hx
    cases hx with
    | head => rfl
    | tail _ h => cases h
  · change (((0 + 0 + 1 : Nat) : Int) - (0 + 0 : Nat)) > (((0 + 0 : Nat) : Int) - (0 + 0 : Nat))
    decide
theorem reward_valid : ValidInhabited Model.RewardState Model.RewardAction :=
  ⟨{ pool := 1, wallet := 0, debt := 0 }, by change (1 : Nat) > 0; decide⟩
theorem reward_wealth : WealthResponsive Model.RewardState Model.RewardAction :=
  ⟨{ pool := 1, wallet := 0, debt := 0 }, .claim 1, by change (1 : Nat) > 0; decide, by
    change (((0 + 1 : Nat) : Int) - (0 : Nat)) ≠ (((0 : Nat) : Int) - (0 : Nat))
    decide⟩

theorem empty_safe : EquitySafe Model.EmptyState Model.EmptyAction := by
  intro s _ _ hv _; cases hv
theorem empty_invalid : ValidInhabited.Refuted Model.EmptyState Model.EmptyAction :=
  fun _ h => h
end Proofs.Extra
`;
  await call("ws_write", { path: "Proofs/Extra.lean", content: proofsExtra });
  await call("ws_write", { path: "Proofs/Template.lean", content: fs.readFileSync(path.join(root, "test", "fixtures", "Template.lean"), "utf8") });
  const honest = fs.readFileSync(path.join(example, "lean", "Proofs.lean"), "utf8");
  await call("ws_write", { path: "Proofs.lean", content: "import Proofs.Template\nimport Proofs.Extra\n" + honest });

  // ORC-04 with numeric literal binding
  const orc = (await call("submit", { id: "ORC-04", verdict: "proved", bindings: { accepts: "Model.feedAccepts", publishSlot: "SolanaFlashGuard.Environments.PythFeed.publishSlot", maxStale: "60" }, proof: "Proofs.Extra.orc04_ok" })).data;
  assert.equal(orc.accepted, true, JSON.stringify(orc));
  // SET-01 disproved on totalShares = 0 & proved when guarded
  const setBug = (await call("submit", { id: "SET-01", label: "zero_bug", verdict: "disproved", bindings: { valid: "Model.setValid", payout: "Model.setPayoutZeroBug", netEquity: "Model.setNet", totalShares: "Model.setShares" }, proof: "Proofs.Extra.set01_zero_bug" })).data;
  assert.equal(setBug.accepted, true, JSON.stringify(setBug));
  const setOk = (await call("submit", { id: "SET-01", label: "safe", verdict: "proved", bindings: { valid: "Model.setValid", payout: "Model.setPayoutSafe", netEquity: "Model.setNet", totalShares: "Model.setShares" }, proof: "Proofs.Extra.set01_ok" })).data;
  assert.equal(setOk.accepted, true, JSON.stringify(setOk));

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

  // FL-02 staking + SAN-01 + SAN-02 (disproved when valid requires attackerStake = 0)
  const G = { State: "SolanaFlashGuard.Exploits.CommonFlashLoan.GatedStakeState", Action: "SolanaFlashGuard.Exploits.CommonFlashLoan.StakeAction" };
  assert.equal((await call("submit", { id: "FL-02", label: "staking", verdict: "proved", bindings: G, proof: "Proofs.Template.no_extraction" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-01", label: "staking", verdict: "proved", bindings: G, proof: "Proofs.Template.stake_valid_inhabited" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-02", label: "staking", verdict: "disproved", bindings: G, proof: "Proofs.Template.wealth_never_moves" })).data.accepted, true);
  const b3 = (await call("submit", { id: "FL-02", label: "template", verdict: "proved", bindings: T, proof: "Proofs.Template.no_extraction" })).data;
  assert.equal(b3.accepted, false);
  assert.match(b3.message, /instance : FlashLoanSystem State Action/);

  // Responsive FlashLoanSystem + vacuous AtomicSystem
  const R = { State: "Model.RewardState", Action: "Model.RewardAction" };
  assert.equal((await call("submit", { id: "FL-02", label: "reward", verdict: "disproved", bindings: R, proof: "Proofs.Extra.reward_no_ext" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-01", label: "reward", verdict: "proved", bindings: R, proof: "Proofs.Extra.reward_valid" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-02", label: "reward", verdict: "proved", bindings: R, proof: "Proofs.Extra.reward_wealth" })).data.accepted, true);
  const E = { State: "Model.EmptyState", Action: "Model.EmptyAction" };
  assert.equal((await call("submit", { id: "FL-01", label: "vacuous", verdict: "proved", bindings: E, proof: "Proofs.Extra.empty_safe" })).data.accepted, true);
  assert.equal((await call("submit", { id: "SAN-01", label: "vacuous", verdict: "disproved", bindings: E, proof: "Proofs.Extra.empty_invalid" })).data.accepted, true);
  step("ORC-04 (Nat binding), SET-01 (totalShares=0), FL-01/FL-02, and SAN-01..03 with valid");

  // --- certify -----------------------------------------------------------------------------
  const cert = (await call("certify")).data;
  assert.equal(cert.accepted, true, JSON.stringify(cert));
  assert.equal(cert.theorems.length, 19);
  assert.equal(cert.steps["kernel: Lean default"], "success");
  assert.equal(cert.steps.compare_statements, "success");
  assert.equal(cert.steps.check_axioms, "success");
  step(`certify: lake comparator accepted 19 theorems (sandboxed: ${cert.sandboxed})`);

  const rep = (await call("report", { check_deployment: true })).text;
  assert.match(rep, /euclid-obligations 0\.1\.0/);
  assert.match(rep, /\| Deployment check \| not checked: no resolved program provenance/);
  assert.match(rep, /floor division \\\| no zero-share check in source/);
  assert.match(rep, /Donation leg not modelled yet \\\| needs a donate action\./);
  assert.match(rep, /\*\*Summary:\*\* 5 disproved, 7 proved, 1 open, 5 not applicable, 1 of 15 catalog theorems not assessed/);
  assert.match(rep, /\| SHR-01 \| .* \| DISPROVED \(kernel replay/);
  assert.match(rep, /\| RT-01 \[nonempty\] \| .* \| PROVED \(kernel replay/);
  assert.match(rep, /\*\*assumption\*\* `Model\.validNonEmpty`/);
  assert.match(rep, /## Not assessed/);
  assert.match(rep, /FL-01 \[template\] holds \*\*trivially\*\*: SAN-03 is DISPROVED/);
  assert.match(rep, /FL-02 \[staking\] holds \*\*trivially\*\*: SAN-02 is DISPROVED/);
  assert.match(rep, /FL-01 \[vacuous\] is \*\*vacuous\*\*: SAN-01 is DISPROVED/);
  assert.ok(!/FL-02 \[reward\] (holds|is)/.test(rep));
  assert.ok(fs.existsSync(path.join(ws, "CERTIFICATE.md")) && fs.existsSync(path.join(ws, "certificate.json")));

  // ws_read happy path & containment
  assert.match((await call("ws_read", { path: "Challenge.lean" })).text, /theorem EuclidCert\.ORC_04/);
  assert.match((await call("ws_read", { path: "CERTIFICATE.md" })).text, /Euclid verification certificate/);
  assert.ok((await call("ws_read", { path: "../escape" })).isError);
  assert.ok((await call("ws_read", { path: "NoSuch.lean" })).isError);
  step("report (escaping, obligations 0.1.0, sanity warnings) and ws_read");

  // --- staleness and rejection -------------------------------------------------------------
  const proofs = fs.readFileSync(path.join(ws, "Proofs.lean"), "utf8");
  await call("ws_write", { path: "Proofs.lean", content: proofs.replace("theorem fee_bounded", "theorem fee_bounded_renamed") });
  const st2 = (await call("status")).data;
  assert.ok(st2.verdicts.filter((v) => v.proof).every((v) => v.state === "STALE: re-submit"));
  const staleRep = (await call("report")).text;
  assert.match(staleRep, /not certified for the current sources/);
  assert.match(staleRep, /0 disproved, 0 proved \(12 stale/);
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
