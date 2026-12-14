// Runs the toy-vault audit through the MCP server in an isolated workspace directory.
// Usage: node examples/toy-vault/run.mjs [--paranoid]      (after `npm run build`)
import { Client } from "@modelcontextprotocol/sdk/client/index.js";
import { StdioClientTransport } from "@modelcontextprotocol/sdk/client/stdio.js";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(here, "..", "..");
const paranoid = process.argv.includes("--paranoid");
const demoHome = process.env.EUCLID_HOME || fs.mkdtempSync(path.join(os.tmpdir(), "euclid-demo-"));
const ownHome = !process.env.EUCLID_HOME;
const client = new Client({ name: "toy-vault-demo", version: "0" });
await client.connect(new StdioClientTransport({
  command: process.execPath,
  args: [path.join(root, "dist", "index.js")],
  env: { ...process.env, EUCLID_HOME: demoHome },
}));
const call = async (name, args = {}) => {
  const r = await client.callTool({ name, arguments: args }, undefined, { timeout: 1_500_000 });
  const text = r.content.map((c) => c.text).join("\n");
  if (r.isError) throw new Error(`${name}: ${text}`);
  return text;
};
const lean = (f) => fs.readFileSync(path.join(here, "lean", f), "utf8");
const srcRel = "examples/toy-vault/program/src/lib.rs";
const srcAbs = path.join(root, srcRel);

try {
  console.log(await call("workspace_init", { name: `toy-vault-${Date.now().toString(36)}`, target_path: srcAbs, notes: "Example target with two planted bugs." }));
  await call("ws_write", { path: "Model.lean", content: lean("Model.lean") });
  await call("ws_write", { path: "Proofs.lean", content: lean("Proofs.lean") });
  console.log(await call("check"));

  for (const m of [
    { lean: "Model.Vault", kind: "definition", source: srcRel, lines: "50-54", note: "totalAssets is the live vault_ata balance read on lines 18 and 35" },
    { lean: "Model.valid", kind: "definition", source: srcRel, lines: "53", note: "fee_bps < 10_000, enforced at initialize" },
    { lean: "Model.mintedShares", kind: "definition", source: srcRel, lines: "21-25", note: "floor division; the source has no zero-share check" },
    { lean: "Model.assetsTaken", kind: "definition", source: srcRel, lines: "28", note: "transfer of the full `assets` regardless of shares" },
    { lean: "Model.grossOut", kind: "definition", source: srcRel, lines: "39" },
    { lean: "Model.withdrawFee", kind: "definition", source: srcRel, lines: "40", note: "floor-rounded fee" },
    { lean: "Model.netOut", kind: "definition", source: srcRel, lines: "41" },
    { lean: "Model.validNonEmpty", kind: "assumption", source: "", note: "RT-01 [nonempty] covers only vaults with shares > 0 and balance > 0; the complement is covered by RT-01 [any_state]" },
    { lean: "u64 / u128 overflow", kind: "omission", source: srcRel, note: "amounts are Nat; the u128 intermediates cannot overflow for u64 inputs, and the final `as u64` casts are not modelled" },
    { lean: "total_assets == 0 division panic", kind: "omission", source: srcRel, lines: "24", note: "when total_shares > 0 and total_assets = 0, Rust panics on `/ 0` whereas Lean `mulDivFloor` returns 0; none of the modelled theorems rely on that case" },
    { lean: "account validation", kind: "omission", source: srcRel, note: "signer / owner / PDA checks are outside this model" },
  ]) await call("map_code", m);

  const V = { valid: "Model.valid" };
  const submit = async (a) => console.log(JSON.parse(await call("submit", a)).message);
  await submit({ id: "SHR-01", verdict: "disproved", bindings: { ...V, minted: "Model.mintedShares", taken: "Model.assetsTaken" }, proof: "Proofs.zero_share_theft" });
  await submit({ id: "FEE-01", verdict: "disproved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.fee_can_be_zero" });
  await submit({ id: "FEE-02", verdict: "proved", bindings: { ...V, fee: "Model.withdrawFee" }, proof: "Proofs.fee_bounded" });
  await submit({ id: "RT-01", label: "nonempty", verdict: "proved", bindings: { valid: "Model.validNonEmpty", roundTrip: "Model.depositThenWithdraw" }, proof: "Proofs.round_trip_no_profit" });
  await submit({ id: "RT-01", label: "any_state", verdict: "disproved", bindings: { ...V, roundTrip: "Model.depositThenWithdraw" }, proof: "Proofs.round_trip_profit_when_empty" });
  await submit({ id: "SHR-02", verdict: "open", reason: "The donate-then-redeem leg is not modelled in this example." });
  await submit({ id: "RT-02", verdict: "open", reason: "No separate stateful two-leg (legIn/legOut) wrapper is modelled; see RT-01." });
  for (const id of ["FL-01", "FL-02", "FL-03", "INV-01", "ACC-01"]) {
    await submit({ id, verdict: "open", reason: "No step function / AtomicSystem / FlashLoanSystem instance is modelled in this example." });
  }
  await submit({ id: "AUTH-01", verdict: "open", reason: "Account and signer validation is omitted from this arithmetic-only example model." });
  await submit({ id: "MATH-01", verdict: "open", reason: "u64 cast bounds and overflow reverts are omitted from this Nat-based example model." });
  for (const id of ["ORC-01", "ORC-02", "ORC-03", "ORC-04", "ORC-05", "ORC-06", "SLT-01", "CYC-01", "CYC-02", "SET-01"]) {
    await submit({ id, verdict: "not_applicable", reason: "toy-vault reads no oracle or second rate, pays no rewards, routes no swaps and carries no pending loss." });
  }
  console.log(await call("certify", { paranoid }));
  console.log(await call("report"));
  console.log(JSON.parse(await call("status")).workspace);
} finally {
  await client.close();
  if (ownHome) fs.rmSync(demoHome, { recursive: true, force: true });
}
