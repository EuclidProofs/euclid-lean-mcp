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

// --- discovery ---------------------------------------------------------------------------
const tools = (await client.listTools()).tools.map((t) => t.name).sort();
assert.deepEqual(tools, ["catalog", "certify", "check", "doctor", "guide", "library", "map_code", "report", "resolve_program", "status", "submit", "theorem", "workspace_init", "ws_read", "ws_write"]);
assert.equal((await client.listPrompts()).prompts[0].name, "verify-solana-program");
step("15 tools and the prompt are listed");

assert.match((await call("guide")).text, /Refute first/);
assert.match((await call("guide", { section: 5 })).text, /^## 5\. What the judge rejects/);
const cat = (await call("catalog")).data;
assert.equal(cat.length, 18);
step("guide and an 18-theorem catalog");

const thm = (await call("theorem", { id: "RT-01", bindings: { valid: "Model.validNonEmpty", roundTrip: "Model.depositThenWithdraw" } })).data;
assert.match(thm.property, /def RoundTripNoProfit/);
assert.match(thm.refutation_form, /∃ \(s : S\) \(x : Nat\), valid s ∧ roundTrip s x > x/);
assert.equal(thm.your_theorem_types.to_prove, "Euclid.Obligations.RoundTripNoProfit Model.validNonEmpty Model.depositThenWithdraw");
step("theorem returns Lean text read from Obligations.lean and the instantiated type");

assert.match((await call("library", { action: "search", query: "mulDivFloor_le_of_mul_le", declarations_only: true })).text, /FixedPoint\.lean:\d+: theorem mulDivFloor_le_of_mul_le/);
assert.match((await call("library", { action: "list" })).text, /euclid-obligations\/Euclid\/Obligations\.lean/);
assert.ok((await call("library", { action: "read", path: "../../etc/passwd" })).isError);
step("library list / search / path containment");

// --- workspace ---------------------------------------------------------------------------
const init = await call("workspace_init", { name: "toy-vault", target_path: path.join(example, "program"), target_commit: "example" });
assert.ok(!init.isError, init.text);
const ws = path.join(home, "toy-vault");
assert.ok(fs.existsSync(path.join(ws, "lake-manifest.json")));
step("workspace_init builds the library");

assert.ok((await call("ws_write", { path: "lakefile.toml", content: "x" })).isError);
assert.ok((await call("ws_write", { path: "../escape.lean", content: "x" })).isError);
const initCtor = await call("ws_write", { path: "Model/Ix.lean", content: "inductive Model.Ix where\n  | initialize (n : Nat)\n  | deposit (n : Nat)\ndef Model.f : Model.Ix → Nat\n  | .initialize n => n\n  | .deposit n => n\n" });
assert.ok(!/Lint findings/.test(initCtor.text), initCtor.text);
assert.match((await call("ws_write", { path: "Model/Ix.lean", content: "initialize foo : Nat ← pure 1\n" })).text, /forbidden token `initialize`/);
fs.rmSync(path.join(home, "toy-vault", "Model"), { recursive: true });
await call("ws_write", { path: "Model.lean", content: fs.readFileSync(path.join(example, "lean", "Model.lean"), "utf8") });
await call("ws_write", { path: "Proofs.lean", content: fs.readFileSync(path.join(example, "lean", "Proofs.lean"), "utf8") });
const chk = (await call("check")).data;
assert.equal(chk.ok, true, JSON.stringify(chk));
step("ws_write is confined to Model*/Proofs*; check compiles both");

// a broken proof comes back with position and goal
await call("ws_write", { path: "Proofs/Broken.lean", content: "import Model\ntheorem Proofs.broken (n : Nat) : n + 1 > n + 2 := by\n  omega\n" });
const broken = (await call("check", { path: "Proofs/Broken.lean" })).data;
assert.equal(broken.ok, false);
assert.equal(broken["Proofs/Broken.lean"].diagnostics[0].line, 3);
assert.match(broken["Proofs/Broken.lean"].diagnostics[0].message, /omega could not prove the goal/);
fs.rmSync(path.join(ws, "Proofs", "Broken.lean"));
step("check reports a failing tactic with its line and message");

await call("map_code", { lean: "Model.mintedShares", kind: "definition", source: "program/src/lib.rs", lines: "22-26", note: "floor division; no zero-share check in source" });
await call("map_code", { lean: "Model.withdrawFee", kind: "definition", source: "program/src/lib.rs", lines: "41" });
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
// (a) claim PROVED with a proof of a different property
const c1 = (await call("submit", { id: "FEE-01", label: "cheat", verdict: "proved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.fee_bounded" })).data;
assert.equal(c1.accepted, false);
assert.match(c1.diagnostics[0].message, /[Tt]ype mismatch|mismatch/);
// (b) claim PROVED using the refutation (wrong polarity)
const c2 = (await call("submit", { id: "FEE-01", label: "cheat", verdict: "proved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.fee_can_be_zero" })).data;
assert.equal(c2.accepted, false);
// (c) inject Lean through a binding
const c3 = await call("submit", { id: "FEE-01", label: "cheat", verdict: "proved", bindings: { valid: "Model.valid) := sorry --", fee: "Model.withdrawFee" }, proof: "Proofs.fee_bounded" });
assert.ok(c3.isError && /plain Lean identifier/.test(c3.text));
// (d) bind to something that lives in Proofs, not in the model
const c4 = (await call("submit", { id: "FEE-02", label: "cheat", verdict: "proved", bindings: { valid: "Proofs.fee_bounded", fee: "Model.withdrawFee" }, proof: "Proofs.fee_bounded" })).data;
assert.equal(c4.accepted, false);
step("wrong property, wrong polarity, injected binding, out-of-model binding: all rejected");

const cheat = (body) => `import Model\nimport Euclid.Obligations\nopen Euclid.Obligations\nnamespace Proofs\n${body}\nend Proofs\n`;
const withCheat = async (body) => {
  await call("ws_write", { path: "Proofs/Cheat.lean", content: cheat(body) });
  const src = fs.readFileSync(path.join(example, "lean", "Proofs.lean"), "utf8");
  fs.writeFileSync(path.join(ws, "Proofs.lean"), "import Proofs.Cheat\n" + src);
  const r = (await call("submit", { id: "FEE-01", label: "cheat", verdict: "proved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.cheat" })).data;
  return r;
};
const stmt = "FeeNeverZero Model.valid Model.withdrawFee";
// (e) lint layer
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
// (f) constructs lint does not know: the axiom check must catch them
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
// that one targets FEE-01's statement with a FEE-02 proof: rejected on type; now submit it for the right theorem
const r7 = (await call("submit", { id: "FEE-02", label: "cheat", verdict: "proved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.cheat" })).data;
assert.equal(r6.accepted, false);
assert.equal(r7.accepted, false, JSON.stringify(r7));
assert.ok(r7.axioms.some((a) => /native|ofReduceBool|trustCompiler/.test(a)), JSON.stringify(r7));
step("sorry / axiom / native_decide / skipKernelTC stopped by lint; sorryAx and `decide +native` stopped by the axiom check");

// restore honest sources
fs.rmSync(path.join(ws, "Proofs", "Cheat.lean"));
await call("ws_write", { path: "Proofs.lean", content: fs.readFileSync(path.join(example, "lean", "Proofs.lean"), "utf8") });

// --- the rest of the catalog -------------------------------------------------------------
assert.ok((await call("submit", { id: "FL-01", verdict: "open" })).isError); // reason required
await call("submit", { id: "SHR-02", verdict: "open", reason: "Donation leg not modelled yet; needs a donate action and a redeem-after-donation function." });
for (const id of ["ORC-01", "ORC-02", "ORC-03", "ORC-04", "SLT-01", "CYC-01", "SET-01"]) {
  await call("submit", { id, verdict: "not_applicable", reason: "toy-vault reads no oracle, has no reward claims, no routing and no pending-loss accounting." });
}
const st = (await call("status")).data;
assert.deepEqual(st.no_verdict_yet, ["FL-01", "FL-02", "INV-01"]);
assert.ok(st.verdicts.every((v) => v.state !== "certified"));
step("open / not_applicable need a reason; status lists what is left");

// --- bundle theorem + sanity, on the library's own template model -----------------------
await call("ws_write", { path: "Proofs/Template.lean", content: fs.readFileSync(path.join(root, "test", "fixtures", "Template.lean"), "utf8") });
const honest = fs.readFileSync(path.join(example, "lean", "Proofs.lean"), "utf8");
await call("ws_write", { path: "Proofs.lean", content: "import Proofs.Template\n" + honest });
const T = { State: "SolanaFlashGuard.Template.ExampleVaultState", Action: "SolanaFlashGuard.Template.ExampleAction" };
const b1 = (await call("submit", { id: "FL-01", label: "template", verdict: "proved", bindings: T, proof: "Proofs.Template.equity_safe" })).data;
assert.equal(b1.accepted, true, JSON.stringify(b1));
assert.match(b1.message, /also submit SAN-01, SAN-03 with label "template"/);
assert.equal((await call("submit", { id: "SAN-01", label: "template", verdict: "proved", bindings: T, proof: "Proofs.Template.valid_inhabited" })).data.accepted, true);
assert.equal((await call("submit", { id: "SAN-03", label: "template", verdict: "disproved", bindings: T, proof: "Proofs.Template.equity_never_moves" })).data.accepted, true);
// a type that has no FlashLoanSystem instance is rejected at the statement stage
const b2 = (await call("submit", { id: "FL-01", label: "noinst", verdict: "proved", bindings: { State: "Model.Vault", Action: "Nat" }, proof: "Proofs.Template.equity_safe" })).data;
assert.equal(b2.accepted, false);
assert.match(b2.message, /does not type-check against Model/);
assert.match(b2.message, /instance : AtomicSystem State Action/);
// FL-02 needs the richer class: the staking model has it, the template model does not
const G = { State: "SolanaFlashGuard.Exploits.CommonFlashLoan.GatedStakeState", Action: "SolanaFlashGuard.Exploits.CommonFlashLoan.StakeAction" };
assert.equal((await call("submit", { id: "FL-02", label: "staking", verdict: "proved", bindings: G, proof: "Proofs.Template.no_extraction" })).data.accepted, true);
assert.equal((await call("submit", { id: "SAN-01", label: "staking", verdict: "proved", bindings: G, proof: "Proofs.Template.stake_valid_inhabited" })).data.accepted, true);
assert.equal((await call("submit", { id: "SAN-02", label: "staking", verdict: "proved", bindings: G, proof: "Proofs.Template.wealth_responsive" })).data.accepted, true);
const b3 = (await call("submit", { id: "FL-02", label: "template", verdict: "proved", bindings: T, proof: "Proofs.Template.no_extraction" })).data;
assert.equal(b3.accepted, false);
assert.match(b3.message, /instance : FlashLoanSystem State Action/);
step("FL-01 on an AtomicSystem, FL-02 on a FlashLoanSystem, sanity theorems, missing instances rejected");

// --- certify -----------------------------------------------------------------------------
const cert = (await call("certify")).data;
assert.equal(cert.accepted, true, JSON.stringify(cert));
assert.equal(cert.theorems.length, 11);
assert.equal(cert.steps["kernel: Lean default"], "success");
assert.equal(cert.steps.compare_statements, "success");
assert.equal(cert.steps.check_axioms, "success");
step(`certify: lake comparator accepted 11 theorems (sandboxed: ${cert.sandboxed})`);

const rep = (await call("report")).text;
assert.match(rep, /\*\*Summary:\*\* 3 disproved, 4 proved, 1 open, 7 not applicable, 1 of 15 catalog theorems not assessed/);
assert.match(rep, /\| SHR-01 \| .* \| DISPROVED \(kernel replay/);
assert.match(rep, /\| RT-01 \[nonempty\] \| .* \| PROVED \(kernel replay/);
assert.match(rep, /\*\*assumption\*\* `Model\.validNonEmpty`/);
assert.match(rep, /## Not assessed/);
assert.ok(!/FL-02 \[staking\] (holds|is)/.test(rep), "the staking model passes its sanity theorems, so no warning");
assert.match(rep, /FL-01 \[template\] holds \*\*trivially\*\*: SAN-03 is DISPROVED, so no modelled action changes protocol equity in any state/);
assert.ok(fs.existsSync(path.join(ws, "CERTIFICATE.md")) && fs.existsSync(path.join(ws, "certificate.json")));
step("report: findings first, assumptions and unassessed theorems listed");

// --- staleness and rejection -------------------------------------------------------------
const proofs = fs.readFileSync(path.join(ws, "Proofs.lean"), "utf8");
await call("ws_write", { path: "Proofs.lean", content: proofs.replace("theorem fee_bounded", "theorem fee_bounded_renamed") });
const st2 = (await call("status")).data;
assert.ok(st2.verdicts.filter((v) => v.proof).every((v) => v.state === "STALE: re-submit"));
assert.match((await call("report")).text, /not certified for the current sources/);
const cert2 = (await call("certify")).data;
assert.equal(cert2.accepted, false);
assert.match(cert2.detail, /fee_bounded/);
step("editing sources makes verdicts stale; certify rejects a Solution whose proof is gone");

await call("ws_write", { path: "Proofs.lean", content: proofs });
assert.equal((await call("certify")).data.accepted, true);
step("restoring the proof certifies again");

await client.close();
fs.rmSync(home, { recursive: true, force: true });
console.log(`\n${passed} checks passed`);
