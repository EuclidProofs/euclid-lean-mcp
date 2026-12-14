import SolanaFlashGuard.Core.FixedPoint

/-!
# Hostile Constant-Product AMM Environment (Raydium / Orca / Meteora CP)

Models an external `x * y = k` liquidity pool on Solana with exact integer math.
Proves the fundamental flash-loan oracle warning: with an unbounded flash-loan
budget `B`, an attacker can push an AMM's spot price strictly above ANY target
threshold in a single atomic swap—and then unwind in the same transaction.
-/

namespace SolanaFlashGuard.Environments

open SolanaFlashGuard.Core

/-- Constant-product AMM pool state (`reserveA`, `reserveB` in base units). -/
structure ConstantProductAMM where
  reserveA : Nat
  reserveB : Nat
  feeBps   : Nat
  h_posA   : reserveA > 0
  h_posB   : reserveB > 0
  h_fee    : feeBps < BPS

/-- Spot price of token A in terms of token B, scaled by `RATE_SCALE`. -/
def ConstantProductAMM.spotPriceAInB (pool : ConstantProductAMM) : Nat :=
  mulDivFloor pool.reserveB RATE_SCALE pool.reserveA

/-- Exact integer output for swapping `amountInB` of token B into the pool for token A. -/
def ConstantProductAMM.quoteBToA (pool : ConstantProductAMM) (amountInB : Nat) : Nat :=
  let effectiveIn := applyFeeFloor amountInB pool.feeBps
  mulDivFloor pool.reserveA effectiveIn (pool.reserveB + effectiveIn)

/-- State after swapping `amountInB` of token B into the pool (pumping price of A). -/
def ConstantProductAMM.swapBForA (pool : ConstantProductAMM) (amountInB : Nat) :
    ConstantProductAMM :=
  let outA := pool.quoteBToA amountInB
  let newA := if outA < pool.reserveA then pool.reserveA - outA else 1
  { reserveA := newA
    reserveB := pool.reserveB + amountInB
    feeBps   := pool.feeBps
    h_posA   := by
      dsimp only [newA]
      split <;> omega
    h_posB   := by have := pool.h_posB; omega
    h_fee    := pool.h_fee }

/-- `quoteBToA` is always strictly less than `reserveA` (pool can never be emptied). -/
theorem ConstantProductAMM.quoteBToA_lt_reserveA (pool : ConstantProductAMM) (amountInB : Nat) :
    pool.quoteBToA amountInB < pool.reserveA := by
  unfold quoteBToA mulDivFloor
  dsimp only
  have hposA : pool.reserveA > 0 := pool.h_posA
  have hposB : pool.reserveB > 0 := pool.h_posB
  let eff := applyFeeFloor amountInB pool.feeBps
  change pool.reserveA * eff / (pool.reserveB + eff) < pool.reserveA
  have hden : pool.reserveB + eff > 0 := by omega
  apply (Nat.div_lt_iff_lt_mul hden).mpr
  have hmul : pool.reserveA * (pool.reserveB + eff) =
      pool.reserveA * pool.reserveB + pool.reserveA * eff := Nat.mul_add _ _ _
  have hposAB : pool.reserveA * pool.reserveB > 0 := Nat.mul_pos hposA hposB
  omega

/-- Adversarial Flash-Loan Theorem: an attacker with unbounded budget `B` can pump
    a constant-product AMM's spot price strictly above ANY `target` in ONE swap. -/
theorem ConstantProductAMM.flash_pump_exceeds_any_price
    (pool : ConstantProductAMM) (target : Nat) :
    ∃ amountInB : Nat, (pool.swapBForA amountInB).spotPriceAInB > target := by
  refine ⟨(target + 1) * pool.reserveA, ?_⟩
  unfold spotPriceAInB swapBForA mulDivFloor
  dsimp only
  have hlt : pool.quoteBToA ((target + 1) * pool.reserveA) < pool.reserveA :=
    pool.quoteBToA_lt_reserveA _
  simp only [hlt, ↓reduceIte]
  have hnewA_pos : pool.reserveA - pool.quoteBToA ((target + 1) * pool.reserveA) > 0 := by omega
  have hnewA_le : pool.reserveA - pool.quoteBToA ((target + 1) * pool.reserveA) ≤ pool.reserveA :=
    Nat.sub_le _ _
  have hscale : RATE_SCALE ≥ 1 := by decide
  have h1 : (target + 1) * (pool.reserveA - pool.quoteBToA ((target + 1) * pool.reserveA)) ≤
      (target + 1) * pool.reserveA :=
    Nat.mul_le_mul_left (target + 1) hnewA_le
  have h2 : (target + 1) * pool.reserveA ≤
      (pool.reserveB + (target + 1) * pool.reserveA) * RATE_SCALE := by
    have ha : (target + 1) * pool.reserveA ≤ pool.reserveB + (target + 1) * pool.reserveA :=
      Nat.le_add_left _ _
    have hb : pool.reserveB + (target + 1) * pool.reserveA ≤
        (pool.reserveB + (target + 1) * pool.reserveA) * RATE_SCALE := by
      simpa using Nat.mul_le_mul_left (pool.reserveB + (target + 1) * pool.reserveA) hscale
    exact Nat.le_trans ha hb
  have hge : target + 1 ≤
      (pool.reserveB + (target + 1) * pool.reserveA) * RATE_SCALE /
        (pool.reserveA - pool.quoteBToA ((target + 1) * pool.reserveA)) :=
    (Nat.le_div_iff_mul_le hnewA_pos).mpr (Nat.le_trans h1 h2)
  omega

/-- Spot price of token B in terms of token A, scaled by `RATE_SCALE`. -/
def ConstantProductAMM.spotPriceBInA (pool : ConstantProductAMM) : Nat :=
  mulDivFloor pool.reserveA RATE_SCALE pool.reserveB

/-- Exact integer output for swapping `amountInA` of token A into the pool for token B. -/
def ConstantProductAMM.quoteAToB (pool : ConstantProductAMM) (amountInA : Nat) : Nat :=
  let effectiveIn := applyFeeFloor amountInA pool.feeBps
  mulDivFloor pool.reserveB effectiveIn (pool.reserveA + effectiveIn)

/-- State after swapping `amountInA` of token A into the pool (pumping price of B). -/
def ConstantProductAMM.swapAForB (pool : ConstantProductAMM) (amountInA : Nat) :
    ConstantProductAMM :=
  let outB := pool.quoteAToB amountInA
  let newB := if outB < pool.reserveB then pool.reserveB - outB else 1
  { reserveA := pool.reserveA + amountInA
    reserveB := newB
    feeBps   := pool.feeBps
    h_posA   := by have := pool.h_posA; omega
    h_posB   := by
      dsimp only [newB]
      split <;> omega
    h_fee    := pool.h_fee }

/-- `quoteAToB` is always strictly less than `reserveB` (pool can never be emptied). -/
theorem ConstantProductAMM.quoteAToB_lt_reserveB (pool : ConstantProductAMM) (amountInA : Nat) :
    pool.quoteAToB amountInA < pool.reserveB := by
  unfold quoteAToB mulDivFloor
  dsimp only
  have hposA : pool.reserveA > 0 := pool.h_posA
  have hposB : pool.reserveB > 0 := pool.h_posB
  let eff := applyFeeFloor amountInA pool.feeBps
  change pool.reserveB * eff / (pool.reserveA + eff) < pool.reserveB
  have hden : pool.reserveA + eff > 0 := by omega
  apply (Nat.div_lt_iff_lt_mul hden).mpr
  have hmul : pool.reserveB * (pool.reserveA + eff) =
      pool.reserveB * pool.reserveA + pool.reserveB * eff := Nat.mul_add _ _ _
  have hposBA : pool.reserveB * pool.reserveA > 0 := Nat.mul_pos hposB hposA
  omega

/-- Symmetric flash-loan theorem: an attacker can pump `spotPriceBInA` strictly above ANY
    `target` in ONE swap of token A for token B. -/
theorem ConstantProductAMM.flash_pump_B_exceeds_any_price
    (pool : ConstantProductAMM) (target : Nat) :
    ∃ amountInA : Nat, (pool.swapAForB amountInA).spotPriceBInA > target := by
  refine ⟨(target + 1) * pool.reserveB, ?_⟩
  unfold spotPriceBInA swapAForB mulDivFloor
  dsimp only
  have hlt : pool.quoteAToB ((target + 1) * pool.reserveB) < pool.reserveB :=
    pool.quoteAToB_lt_reserveB _
  simp only [hlt, ↓reduceIte]
  have hnewB_pos : pool.reserveB - pool.quoteAToB ((target + 1) * pool.reserveB) > 0 := by omega
  have hnewB_le : pool.reserveB - pool.quoteAToB ((target + 1) * pool.reserveB) ≤ pool.reserveB :=
    Nat.sub_le _ _
  have hscale : RATE_SCALE ≥ 1 := by decide
  have h1 : (target + 1) * (pool.reserveB - pool.quoteAToB ((target + 1) * pool.reserveB)) ≤
      (target + 1) * pool.reserveB :=
    Nat.mul_le_mul_left (target + 1) hnewB_le
  have h2 : (target + 1) * pool.reserveB ≤
      (pool.reserveA + (target + 1) * pool.reserveB) * RATE_SCALE := by
    have ha : (target + 1) * pool.reserveB ≤ pool.reserveA + (target + 1) * pool.reserveB :=
      Nat.le_add_left _ _
    have hb : pool.reserveA + (target + 1) * pool.reserveB ≤
        (pool.reserveA + (target + 1) * pool.reserveB) * RATE_SCALE := by
      simpa using Nat.mul_le_mul_left (pool.reserveA + (target + 1) * pool.reserveB) hscale
    exact Nat.le_trans ha hb
  have hge : target + 1 ≤
      (pool.reserveA + (target + 1) * pool.reserveB) * RATE_SCALE /
        (pool.reserveB - pool.quoteAToB ((target + 1) * pool.reserveB)) :=
    (Nat.le_div_iff_mul_le hnewB_pos).mpr (Nat.le_trans h1 h2)
  omega

end SolanaFlashGuard.Environments
