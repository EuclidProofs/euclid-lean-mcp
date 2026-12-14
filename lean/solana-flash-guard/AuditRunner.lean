import Lean
import SolanaFlashGuard
import SolanaFlashGuard.Core.AxiomAudit

/-!
# Solana Flash Guard — Automated Kernel Axiom Auditor CLI

Run via `lake exe audit-axioms`.
Verifies every registered exploit counterexample and protocol safety theorem in
`SolanaFlashGuard`, failing with exit code `1` if ANY theorem uses `sorryAx` or
any non-standard / custom `axiom`.

This audit reads axioms from compiled `.olean` files; it does not re-check proofs.
A declaration added with `debug.skipKernelTC` shows no axioms here. CI therefore also
runs `lake check`, which replays every declaration through the kernel.
-/

open Lean
open SolanaFlashGuard.Core

/-- Full registry of kernel-verified theorems audited on every CI build. -/
def auditedTheorems : List (String × Name) := [
  -- 1. Hylo Dual-Rate Donation (Dec 11, 2026)
  ("Hylo #1 (Exploit)",   ``SolanaFlashGuard.Exploits.HyloFamily.hylo_vulnerable_exploit_exists),
  ("Hylo #1 (Fix A)",     ``SolanaFlashGuard.Exploits.HyloFamily.fix_conservative_pricing_preserves_earnPool),
  ("Hylo #1 (Fix B)",     ``SolanaFlashGuard.Exploits.HyloFamily.fix_deviation_guard_preserves_earnPool),
  ("Hylo #1 (Fix C)",     ``SolanaFlashGuard.Exploits.HyloFamily.fix_unified_rate_preserves_earnPool),
  ("Hylo #1 (Flash-Safe)",``SolanaFlashGuard.Exploits.HyloFamily.hylo_conservative_flash_loan_immune),

  -- 2. Epoch-Boundary Crank Race
  ("Hylo-Adj #2 (Exploit)", ``SolanaFlashGuard.Exploits.HyloFamily.epoch_race_exploit_exists),
  ("Hylo-Adj #2 (Fixed)",   ``SolanaFlashGuard.Exploits.HyloFamily.fresh_epoch_guard_eliminates_race),

  -- 3. Reverse-Direction & Slashing/Depeg Rate Arbitrage
  ("Hylo-Adj #3 (Outflow Exploit)", ``SolanaFlashGuard.Exploits.HyloFamily.outflow_underpricing_exploit_exists),
  ("Hylo-Adj #3 (Slash Exploit)",   ``SolanaFlashGuard.Exploits.HyloFamily.slashing_stale_deposit_exploit_exists),
  ("Hylo-Adj #3 (Inflow Fixed)",    ``SolanaFlashGuard.Exploits.HyloFamily.bidirectional_inflow_safe),
  ("Hylo-Adj #3 (Outflow Fixed)",   ``SolanaFlashGuard.Exploits.HyloFamily.bidirectional_outflow_safe),
  ("Hylo-Adj #3 (RoundTrip Fixed)", ``SolanaFlashGuard.Exploits.HyloFamily.bidirectional_roundTrip_non_profitable),

  -- 4. Stability / Earn-Pool Loss-Haircut Front-Running
  ("Hylo-Adj #4 (Exploit)",         ``SolanaFlashGuard.Exploits.HyloFamily.unsettled_loss_frontrun_exploit_exists),
  ("Hylo-Adj #4 (Backing Fixed)",   ``SolanaFlashGuard.Exploits.HyloFamily.settle_before_withdraw_preserves_backing),
  ("Hylo-Adj #4 (Bounded Fixed)",   ``SolanaFlashGuard.Exploits.HyloFamily.settle_before_withdraw_bounded),

  -- 5. Multi-Asset Basket Cycle Arbitrage
  ("Hylo-Adj #5 (Exploit)", ``SolanaFlashGuard.Exploits.HyloFamily.basket_cycle_exploit_exists),
  ("Hylo-Adj #5 (Fixed)",   ``SolanaFlashGuard.Exploits.HyloFamily.unified_numeraire_prevents_all_cycles),

  -- 6. Vault First-Depositor Share Inflation
  ("Common #6 (Exploit)",      ``SolanaFlashGuard.Exploits.CommonFlashLoan.vault_share_inflation_exploit_exists),
  ("Common #6 (Shares Fixed)", ``SolanaFlashGuard.Exploits.CommonFlashLoan.virtual_offset_guarantees_positive_shares),
  ("Common #6 (Donate Fixed)", ``SolanaFlashGuard.Exploits.CommonFlashLoan.virtual_offset_makes_self_donation_unprofitable),

  -- 7. AMM Spot-Price Oracle Manipulation
  ("Common #7 (Exploit)",    ``SolanaFlashGuard.Exploits.CommonFlashLoan.spot_oracle_lending_exploit_exists),
  ("Common #7 (Pyth Fixed)", ``SolanaFlashGuard.Exploits.CommonFlashLoan.pyth_conservative_borrow_bounded),
  ("Common #7 (Conf Fixed)", ``SolanaFlashGuard.Exploits.CommonFlashLoan.pyth_valid_lower_bound_tight),

  -- 8. Integer Rounding & Dust Fee-Bypass Flash Loops
  ("Common #8 (Round Exploit)", ``SolanaFlashGuard.Exploits.CommonFlashLoan.rounding_up_exploit_exists),
  ("Common #8 (Dust Exploit)",  ``SolanaFlashGuard.Exploits.CommonFlashLoan.fee_floor_zero_bypass_exists),
  ("Common #8 (Loop Fixed)",    ``SolanaFlashGuard.Exploits.CommonFlashLoan.iterate_safe_round_trip_le),
  ("Common #8 (Fee Fixed)",     ``SolanaFlashGuard.Exploits.CommonFlashLoan.feeCeil_blocks_dust_bypass),

  -- 9. Same-Slot Flash-Stake Reward & Governance Sniping
  ("Common #9 (Exploit)", ``SolanaFlashGuard.Exploits.CommonFlashLoan.same_slot_sniping_exploit_exists),
  ("Common #9 (Fixed)",   ``SolanaFlashGuard.Exploits.CommonFlashLoan.slot_snapshot_eliminates_flash_sniping),
  ("Common #9 (Loan Neutral)",   ``SolanaFlashGuard.Exploits.CommonFlashLoan.flashLoan_wealth_neutral),
  ("Common #9 (Budget Is Real)", ``SolanaFlashGuard.Exploits.CommonFlashLoan.flashLoan_raises_stake_capacity),
  ("Common #9 (No Extraction)",  ``SolanaFlashGuard.Exploits.CommonFlashLoan.gated_stake_no_atomic_extraction),

  -- 10. Solana CPI / Cross-Instruction Account-Desync & Reentrancy
  ("Common #10 (Exploit)",    ``SolanaFlashGuard.Exploits.CommonFlashLoan.mid_tx_desync_exploit_exists),
  ("Common #10 (Step Fixed)", ``SolanaFlashGuard.Exploits.CommonFlashLoan.hardenedVaultStep_preserves_solvency),
  ("Common #10 (Flash-Safe)", ``SolanaFlashGuard.Exploits.CommonFlashLoan.cei_preserves_solvency_across_all_bundles),

  -- Protocol Template
  ("Template (Flash-Safe)",   ``SolanaFlashGuard.Template.example_protocol_flash_loan_immune),

  -- Core & Environments
  ("Core (Floor ≤ Ceil)",          ``SolanaFlashGuard.Core.mulDivFloor_le_mulDivCeil),
  ("Core (RoundTrip Floor)",       ``SolanaFlashGuard.Core.roundTrip_floor_le),
  ("Core (FeeCeil Pos)",           ``SolanaFlashGuard.Core.feeCeil_pos),
  ("Core (FeeCeil Bounded)",       ``SolanaFlashGuard.Core.feeCeil_le),
  ("Core (Sub FeeCeil)",           ``SolanaFlashGuard.Core.sub_feeCeil_le_applyFeeFloor),
  ("Core (Equity Lifting)",        ``SolanaFlashGuard.Core.equityNonDecreasing_of_step),
  ("Core (Equity WithFlashLoan)",  ``SolanaFlashGuard.Core.EquityNonDecreasing.withFlashLoan),
  ("Core (Extraction Lifting)",    ``SolanaFlashGuard.Core.noAtomicExtraction_of_step),
  ("Env (StakePool Donate)",       ``SolanaFlashGuard.Environments.StakePool.donate_exceeds_any_rate),
  ("Env (StakePool Slash)",        ``SolanaFlashGuard.Environments.StakePool.slash_can_zero),
  ("Env (AMM Flash Pump A)",       ``SolanaFlashGuard.Environments.ConstantProductAMM.flash_pump_exceeds_any_price),
  ("Env (AMM Flash Pump B)",       ``SolanaFlashGuard.Environments.ConstantProductAMM.flash_pump_B_exceeds_any_price),
  ("Env (Pyth Band)",              ``SolanaFlashGuard.Environments.PythFeed.lower_le_upper),
  ("Env (Vault RoundTrip)",        ``SolanaFlashGuard.Environments.TokenVault.deposit_redeem_roundTrip_le)
]

unsafe def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `SolanaFlashGuard }] {}
  IO.println "========================================================================="
  IO.println "  Solana Flash Guard — Lean 4 Kernel Axiom Audit"
  IO.println "========================================================================="
  let mut failures : Nat := 0
  for (label, thmName) in auditedTheorems do
    let attempt ←
      try
        let res ← auditTheorem env thmName
        pure (Except.ok res)
      catch e =>
        pure (Except.error e.toString)
    match attempt with
    | .error err =>
      failures := failures + 1
      IO.println s!"[FAIL] {label} -> {thmName}"
      IO.println s!"       ERROR: {err}"
    | .ok res =>
      let status := if res.passed then "PASS" else "FAIL"
      let axStr :=
        if res.usedAxioms.isEmpty then "(none)"
        else String.intercalate ", " (res.usedAxioms.map toString)
      IO.println s!"[{status}] {label} -> {thmName}"
      IO.println s!"       axioms: {axStr}"
      if !res.passed then
        failures := failures + 1
        let badStr := String.intercalate ", " (res.disallowed.map toString)
        IO.println s!"       DISALLOWED AXIOMS: {badStr}"
  IO.println "========================================================================="
  if failures == 0 then
    IO.println s!"ALL {auditedTheorems.length} THEOREMS PASSED WITH ZERO `sorry` AND ZERO CUSTOM AXIOMS."
    return 0
  else
    IO.println s!"AUDIT FAILED: {failures} theorem(s) contain disallowed axioms or `sorry`."
    return 1
