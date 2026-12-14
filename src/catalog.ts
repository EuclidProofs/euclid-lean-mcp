// The Euclid theorem catalog.
//
// Each entry names a property schema defined in lean/euclid-obligations/Euclid/Obligations.lean.
// The Lean text of every statement is read from that file at runtime (see leanText in core.ts),
// so this file only carries what Lean cannot: applicability, parameter docs, hints, references.

export type ParamKind = "ident" | "nat";

export interface Param {
  name: string;
  kind: ParamKind;
  type: string; // Lean type the bound constant must have
  doc: string;
}

export interface CatalogEntry {
  id: string; // stable catalog id, e.g. "RT-01"
  lean: string; // name inside Euclid.Obligations
  title: string;
  group: "bundle" | "sanity" | "invariant" | "rounding" | "shares" | "oracle" | "timing" | "routing";
  exploitClasses: string[]; // exploit classes of solana-flash-guard this guards against
  instance?: "AtomicSystem" | "FlashLoanSystem"; // class instance the model must declare for State / Action
  params: Param[];
  appliesWhen: string;
  refuteHint: string;
  proveHint: string;
  references: string[]; // library modules / theorems to read
}

const STATE: Param = { name: "State", kind: "ident", type: "Type", doc: "Your protocol + environment state type." };
const ACTION: Param = { name: "Action", kind: "ident", type: "Type", doc: "Your action type (instructions and hostile environment moves)." };
const validOf = (s: string): Param => ({
  name: "valid",
  kind: "ident",
  type: `${s} → Prop`,
  doc: "Precondition the program itself guarantees. Do not add conditions the chain does not enforce.",
});

export const CATALOG: CatalogEntry[] = [
  {
    id: "FL-01",
    lean: "EquitySafe",
    title: "No same-slot bundle lowers protocol equity",
    group: "bundle",
    exploitClasses: ["Hylo dual-rate donation", "CPI / cross-instruction desync", "any flash-loan drain"],
    instance: "AtomicSystem",
    params: [STATE, ACTION],
    appliesWhen: "The program holds pooled value (LP equity, insurance/earn pool, reserves) that instructions can pay out of.",
    refuteHint: "Give a state, a slot and a short action list (usually: hostile environment move, then one protocol instruction) and show equity strictly drops. Close numeric goals with `decide`.",
    proveHint: "Prove equity never drops across ONE step for every action (`cases a`), then `apply equityNonDecreasing_of_step`. Caution: `protocolEquity` returns `Nat`, so `assets - liabilities` truncates deficits to 0 from a 0-surplus state; use `INV-01` or `FL-02` for signed solvency.",
    references: [
      "SolanaFlashGuard/Core/FlashLoan.lean (equityNonDecreasing_of_step)",
      "SolanaFlashGuard/Exploits/HyloFamily/HyloDualRateDonation.lean (hylo_conservative_flash_loan_immune)",
      "SolanaFlashGuard/Exploits/CommonFlashLoan/CPIReentrancyInconsistency.lean",
    ],
  },
  {
    id: "FL-02",
    lean: "NoExtraction",
    title: "No same-slot bundle raises attacker net wealth",
    group: "bundle",
    exploitClasses: ["same-slot reward sniping", "any flash-loan extraction"],
    instance: "FlashLoanSystem",
    params: [STATE, ACTION],
    appliesWhen: "Actions are limited by the attacker's own balance, so you model the attacker's wallet, positions and flash debt in the state (a `FlashLoanSystem`). If action amounts are unconstrained, FL-01 is the right theorem and this one is not applicable.",
    refuteHint: "Build the witness exactly like a `FlashLoanExploit`; `NoExtraction.refuted_of_exploit` converts one.",
    proveHint: "Per-step wealth bound + `noAtomicExtraction_of_step`, or a direct induction with an invariant tied to the bundle's slot (see gated_stake_no_atomic_extraction). `attackerWealth` is `Int`: `omega` handles the casts.",
    references: [
      "SolanaFlashGuard/Core/FlashLoan.lean (noAtomicExtraction_of_step, FlashLoanExploit)",
      "SolanaFlashGuard/Exploits/CommonFlashLoan/SameSlotRewardSniping.lean",
    ],
  },
  {
    id: "SAN-01",
    lean: "ValidInhabited",
    title: "Sanity: some state is valid",
    group: "sanity",
    exploitClasses: [],
    instance: "AtomicSystem",
    params: [STATE, ACTION],
    appliesWhen: "Always, whenever FL-01 or FL-02 is submitted.",
    refuteHint: "If you can refute this your `valid` is contradictory and every bundle theorem is empty. Fix the model.",
    proveHint: "Exhibit one concrete state: `⟨{ … }, by unfold …; decide⟩`.",
    references: [],
  },
  {
    id: "SAN-02",
    lean: "WealthResponsive",
    title: "Sanity: some action can change attacker wealth",
    group: "sanity",
    exploitClasses: [],
    instance: "FlashLoanSystem",
    params: [STATE, ACTION],
    appliesWhen: "Always, whenever FL-02 is submitted.",
    refuteHint: "Refutable when `attackerWealth` is constant across valid states. FL-02 then holds trivially and means nothing unless the attacker's wallet, positions and debt are truly unaffected by every instruction. Usually: model the attacker.",
    proveHint: "Exhibit one valid state (`sys.valid s`) and one action where the attacker's net wealth moves, e.g. a reward claim. Close with `by unfold Model.valid; decide` or `by decide`.",
    references: [],
  },
  {
    id: "SAN-03",
    lean: "EquityResponsive",
    title: "Sanity: some action can change protocol equity",
    group: "sanity",
    exploitClasses: [],
    instance: "AtomicSystem",
    params: [STATE, ACTION],
    appliesWhen: "Always, whenever FL-01 is submitted.",
    refuteHint: "Refutable when no modelled action can move equity in any valid state. FL-01 then holds trivially: a real guarantee only if the model contains every path that pays out.",
    proveHint: "Exhibit one valid state (`sys.valid s`) and one action where equity changes: a fee accrual, an honest gain, a loss.",
    references: [],
  },
  {
    id: "INV-01",
    lean: "InvariantPreserved",
    title: "A named invariant holds at every instruction boundary",
    group: "invariant",
    exploitClasses: ["CPI / cross-instruction desync", "reentrancy", "accounting drift"],
    params: [
      { name: "inv", kind: "ident", type: "S → Prop", doc: "The invariant, e.g. solvency `balance + debt ≥ deposits`." },
      { name: "step", kind: "ident", type: "S → A → S", doc: "Single-instruction transition." },
    ],
    appliesWhen: "The program has an accounting identity that must never break (solvency, supply = sum of balances, collateral ratio floor).",
    refuteHint: "Find the instruction that updates one side before the other (pays out before recording debt). Witness: a state satisfying `inv` and that instruction.",
    proveHint: "`intro s a h; cases a` then unfold the step and `split`; each branch is usually `omega` after `simp only [inv] at *`.",
    references: ["SolanaFlashGuard/Exploits/CommonFlashLoan/CPIReentrancyInconsistency.lean (hardenedVaultStep_preserves_solvency, mid_tx_desync_exploit_exists)"],
  },
  {
    id: "RT-01",
    lean: "RoundTripNoProfit",
    title: "A round trip never returns more than was put in",
    group: "rounding",
    exploitClasses: ["integer rounding loops", "epoch-boundary crank race", "reverse-direction rate arbitrage"],
    params: [
      validOf("S"),
      { name: "roundTrip", kind: "ident", type: "S → Nat → Nat", doc: "Amount out after converting `x` in and straight back (deposit→withdraw, buy→redeem, swap A→B→A)." },
    ],
    appliesWhen: "Any pair of inverse conversions: deposit/withdraw, mint/redeem, swap there and back. Submit one instance per pair (use `label`).",
    refuteHint: "Try: empty pool with a stray balance, ceil rounding on both legs, two different rates for the two legs (stale vs fresh).",
    proveHint: "Bound gross by `mulDivFloor_le_of_mul_le`, feed it `mulDivFloor_mul_le`, expand products, `omega`. Loops follow from `RoundTripNoProfit.loop`.",
    references: [
      "SolanaFlashGuard/Core/FixedPoint.lean (roundTrip_floor_le)",
      "SolanaFlashGuard/Environments/Vault.lean (TokenVault.deposit_redeem_roundTrip_le)",
      "SolanaFlashGuard/Exploits/CommonFlashLoan/RoundingArbitrageLoop.lean",
      "SolanaFlashGuard/Exploits/HyloFamily/EpochBoundaryRace.lean",
    ],
  },
  {
    id: "FEE-01",
    lean: "FeeNeverZero",
    title: "Every nonzero trade pays a nonzero fee",
    group: "rounding",
    exploitClasses: ["dust fee-bypass loops"],
    params: [validOf("S"), { name: "fee", kind: "ident", type: "S → Nat → Nat", doc: "Fee charged on an amount." }],
    appliesWhen: "The program charges a proportional fee and trades can be split into small pieces.",
    refuteHint: "Floor-rounded fee: amount with `amount * feeBps < 10000` gives 0. Try amount 100, feeBps 30. Also try feeBps = 0 if `valid` allows it.",
    proveHint: "Needs ceil rounding and `feeBps > 0` in `valid`: `feeCeil_pos`.",
    references: ["SolanaFlashGuard/Core/FixedPoint.lean (feeCeil_pos, feeFloor_zero_of_small)"],
  },
  {
    id: "FEE-02",
    lean: "FeeBounded",
    title: "The fee never exceeds the amount",
    group: "rounding",
    exploitClasses: ["underflow / truncating subtraction on net amounts"],
    params: [validOf("S"), { name: "fee", kind: "ident", type: "S → Nat → Nat", doc: "Fee charged on an amount." }],
    appliesWhen: "Any `net = gross - fee` computation.",
    refuteHint: "A fee rate that can reach or exceed 100%, or a flat fee added on top.",
    proveHint: "`mulDivFloor_le_of_mul_le (by decide : BPS > 0)` then `Nat.mul_le_mul_left`.",
    references: ["SolanaFlashGuard/Core/FixedPoint.lean (applyFeeFloor_le)"],
  },
  {
    id: "SHR-01",
    lean: "NoZeroShareMint",
    title: "A deposit that mints zero shares takes zero assets",
    group: "shares",
    exploitClasses: ["vault first-depositor share inflation"],
    params: [
      validOf("S"),
      { name: "minted", kind: "ident", type: "S → Nat → Nat", doc: "Shares minted for a deposit of `assets` in state `s`." },
      { name: "taken", kind: "ident", type: "S → Nat → Nat", doc: "Assets actually transferred from the depositor (0 if the instruction reverts)." },
    ],
    appliesWhen: "Share-based vaults / LP tokens / LSTs whose share price depends on a balance others can inflate.",
    refuteHint: "1 share outstanding, balance donated up to D, victim deposits less than D: minted = 0 while taken > 0.",
    proveHint: "Needs a `require!(shares > 0)` (model: taken = 0 when minted = 0), then it is immediate by `split`/`simp`.",
    references: ["SolanaFlashGuard/Exploits/CommonFlashLoan/VaultShareInflation.lean", "SolanaFlashGuard/Environments/Vault.lean"],
  },
  {
    id: "SHR-02",
    lean: "DonationNoProfit",
    title: "Deposit + donate + redeem never returns more than stake + donation",
    group: "shares",
    exploitClasses: ["vault first-depositor share inflation"],
    params: [
      validOf("S"),
      { name: "redeemed", kind: "ident", type: "S → Nat → Nat → Nat", doc: "Assets redeemed after depositing `stake` and donating `donation`, as a function of state, stake, donation." },
    ],
    appliesWhen: "Same as SHR-01. Shows the attacker's own leg of the inflation attack cannot profit.",
    refuteHint: "Only fails if redemption over-credits (ceil rounding on redeem, or pre-existing stray balance).",
    proveHint: "Follow virtual_offset_makes_self_donation_unprofitable.",
    references: ["SolanaFlashGuard/Exploits/CommonFlashLoan/VaultShareInflation.lean (virtual_offset_makes_self_donation_unprofitable)"],
  },
  {
    id: "SET-01",
    lean: "ProRataOfNet",
    title: "Withdrawals pay at most their pro-rata slice of net equity",
    group: "shares",
    exploitClasses: ["stability / earn-pool haircut front-running"],
    params: [
      validOf("P"),
      { name: "payout", kind: "ident", type: "P → Nat → Nat", doc: "Assets paid for redeeming `shares`." },
      { name: "netEquity", kind: "ident", type: "P → Nat", doc: "Assets minus losses not yet socialised." },
      { name: "totalShares", kind: "ident", type: "P → Nat", doc: "Share supply." },
    ],
    appliesWhen: "Pools that can carry a pending / unsettled loss (liquidation shortfall, bad debt, slashing) while withdrawals stay open.",
    refuteHint: "A pool with pendingLoss > 0 where payout is computed from gross assets, or `totalShares = 0` with `payout > 0`.",
    proveHint: "Handle `totalShares p = 0 → payout p shares = 0` (`by_cases h0 : p.totalShares = 0`), then `mulDivFloor_mul_le` on the payout formula.",
    references: ["SolanaFlashGuard/Exploits/HyloFamily/StabilityPoolCascade.lean"],
  },
  {
    id: "ORC-01",
    lean: "EnvBounded",
    title: "A relied-on value is capped independently of attacker-controlled state",
    group: "oracle",
    exploitClasses: ["AMM spot-price oracle manipulation", "stake-pool donation"],
    params: [
      validOf("S"),
      { name: "value", kind: "ident", type: "S → E → Nat", doc: "Borrow power / payout / collateral value as a function of protocol state and the hostile environment `E`." },
      { name: "cap", kind: "ident", type: "S → Nat", doc: "A bound that does not mention `E`." },
    ],
    appliesWhen: "The program prices anything from an AMM reserve ratio, a stake-pool live rate, or any account a third party can move within one transaction.",
    refuteHint: "Use the library's `flash_pump_exceeds_any_price` / `donate_exceeds_any_rate` to pick an environment that beats the cap.",
    proveHint: "Works when value uses `min(spot, oracleLowerBound)` or a cached rate: bound by the non-manipulable argument of `min`.",
    references: [
      "SolanaFlashGuard/Exploits/CommonFlashLoan/SpotOracleManipulation.lean",
      "SolanaFlashGuard/Environments/AMM.lean (flash_pump_exceeds_any_price)",
      "SolanaFlashGuard/Environments/StakePool.lean (donate_exceeds_any_rate)",
    ],
  },
  {
    id: "ORC-02",
    lean: "InflowConservative",
    title: "Inflow pricing never exceeds the live or the cached rate",
    group: "oracle",
    exploitClasses: ["Hylo dual-rate donation", "slashing / depeg stale deposit"],
    params: [{ name: "rate", kind: "ident", type: "Nat → Nat → Nat", doc: "Execution rate for assets coming in, as a function of (live, cached)." }],
    appliesWhen: "The program holds two views of one rate (live vs epoch-cached header) and pays users for assets coming in.",
    refuteHint: "If it uses the live rate: live > cached. If it uses the cached rate: live < cached (slash).",
    proveHint: "`⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩` when the rate is a `min`.",
    references: ["SolanaFlashGuard/Environments/Oracle.lean", "SolanaFlashGuard/Exploits/HyloFamily/ReverseDonationRedemption.lean"],
  },
  {
    id: "ORC-03",
    lean: "OutflowConservative",
    title: "Outflow pricing is never below the live or the cached rate",
    group: "oracle",
    exploitClasses: ["reverse-direction donation redemption"],
    params: [{ name: "rate", kind: "ident", type: "Nat → Nat → Nat", doc: "Rate charged for assets going out, as a function of (live, cached)." }],
    appliesWhen: "Same two-rate setup, for assets leaving the protocol.",
    refuteHint: "Mirror image of ORC-02.",
    proveHint: "`⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩` when the rate is a `max`.",
    references: ["SolanaFlashGuard/Environments/Oracle.lean", "SolanaFlashGuard/Exploits/HyloFamily/ReverseDonationRedemption.lean"],
  },
  {
    id: "ORC-04",
    lean: "StalenessEnforced",
    title: "Accepted prices are not from the future and not older than maxStale slots",
    group: "oracle",
    exploitClasses: ["stale oracle", "epoch-boundary crank race"],
    params: [
      { name: "accepts", kind: "ident", type: "F → Slot → Prop", doc: "The program's own acceptance check for a feed at slot `now`." },
      { name: "publishSlot", kind: "ident", type: "F → Slot", doc: "Slot the feed was published at." },
      { name: "maxStale", kind: "nat", type: "Nat", doc: "The staleness bound the program claims (a literal or a constant)." },
    ],
    appliesWhen: "The program reads Pyth / Switchboard / any cached header with a publish slot or epoch.",
    refuteHint: "A feed the check accepts with `now - publishSlot > maxStale`, or with `publishSlot > now`.",
    proveHint: "Unfold the acceptance predicate and project the two conjuncts. `omega` needs `simp only [Slot] at *` first.",
    references: ["SolanaFlashGuard/Environments/Oracle.lean (PythFeed.isValid)"],
  },
  {
    id: "SLT-01",
    lean: "SlotGated",
    title: "Claims / votes / exits only strictly after the entry slot",
    group: "timing",
    exploitClasses: ["same-slot flash-stake reward / governance sniping"],
    params: [
      { name: "canAct", kind: "ident", type: "S → Slot → Prop", doc: "Condition under which the claim / vote / exit succeeds at slot `now`." },
      { name: "entrySlot", kind: "ident", type: "S → Slot", doc: "Slot the position was (last) entered or topped up." },
    ],
    appliesWhen: "Rewards, votes or exits are proportional to a balance that can be created within the same slot.",
    refuteHint: "A state where the claim succeeds with `now = entrySlot` (no snapshot, `>=` instead of `>`).",
    proveHint: "Unfold `canAct`; the bound is one of its conjuncts.",
    references: ["SolanaFlashGuard/Exploits/CommonFlashLoan/SameSlotRewardSniping.lean"],
  },
  {
    id: "CYC-01",
    lean: "NoProfitableCycle",
    title: "No swap route that returns to its starting asset is profitable",
    group: "routing",
    exploitClasses: ["multi-asset basket cycle arbitrage", "fee-rebate self loop"],
    params: [
      { name: "route", kind: "ident", type: "Asset → List Asset → Nat → Nat", doc: "Amount out after swapping from the start asset through each asset in the list." },
    ],
    appliesWhen: "Multi-collateral baskets or routers where the program quotes pairwise conversions itself.",
    refuteHint: "Three assets with one stale pairwise rate; a single 3-hop cycle with concrete prices.",
    proveHint: "Prove a numeraire-value bound per hop, lift by induction on the path (execRoute_numeraire_non_increasing).",
    references: ["SolanaFlashGuard/Exploits/HyloFamily/FeeRebateSelfLoop.lean"],
  },
];

export const byId = new Map(CATALOG.map((e) => [e.id, e]));

/** Which sanity theorems a bundle theorem depends on to be non-vacuous. */
export const SANITY_FOR: Record<string, string[]> = {
  "FL-01": ["SAN-01", "SAN-03"],
  "FL-02": ["SAN-01", "SAN-02"],
};
