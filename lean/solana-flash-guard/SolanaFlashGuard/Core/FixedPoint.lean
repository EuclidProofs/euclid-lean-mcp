/-!
# Solana Fixed-Point & Exact Integer Arithmetic

Solana programs operate on integer lamports and SPL token base units (`u64` / `u128`),
never real numbers. Rounding direction errors are one of the most common sources of
flash-loan amplified exploits.

This module defines exact `Nat` floor/ceiling multiplication-division primitives and
proves the core monotonicity and anti-rounding-arbitrage invariants used across all
exploit and defense proofs.
-/

namespace SolanaFlashGuard.Core

/-- Basis points denominator (100% = 10_000 bps). -/
abbrev BPS : Nat := 10000

/-- Solana lamports per SOL (1 SOL = 10^9 lamports). -/
abbrev LAMPORTS_PER_SOL : Nat := 1000000000

/-- Standard 1e9 fixed-point precision for LST exchange rates and share prices. -/
abbrev RATE_SCALE : Nat := 1000000000

/-- Exact integer floor of `(a * b) / c`. Returns `0` when `c = 0`. -/
def mulDivFloor (a b c : Nat) : Nat :=
  (a * b) / c

/-- Exact integer ceiling of `(a * b) / c`. Returns `0` when `c = 0`. -/
def mulDivCeil (a b c : Nat) : Nat :=
  if c == 0 then 0 else (a * b + c - 1) / c

/-- Fee deducted (rounded UP against the user) for a given basis-point fee. -/
def feeCeil (amount feeBps : Nat) : Nat :=
  mulDivCeil amount feeBps BPS

/-- Fee deducted (rounded DOWN — vulnerable pattern for dust-loop bypasses). -/
def feeFloor (amount feeBps : Nat) : Nat :=
  mulDivFloor amount feeBps BPS

/-- Apply a basis-point fee conservatively (output rounded DOWN). -/
def applyFeeFloor (amount feeBps : Nat) : Nat :=
  mulDivFloor amount (BPS - feeBps) BPS

theorem mulDivFloor_le_mulDivCeil (a b c : Nat) (hc : c > 0) :
    mulDivFloor a b c ≤ mulDivCeil a b c := by
  unfold mulDivFloor mulDivCeil
  have hne : (c == 0) = false := by
    cases c with
    | zero => omega
    | succ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply Nat.div_le_div_right
  omega

theorem mulDivFloor_mul_le (a b c : Nat) :
    mulDivFloor a b c * c ≤ a * b := by
  unfold mulDivFloor
  exact Nat.div_mul_le_self (a * b) c

theorem le_mulDivCeil_mul (a b c : Nat) (hc : c > 0) :
    a * b ≤ mulDivCeil a b c * c := by
  unfold mulDivCeil
  have hne : (c == 0) = false := by
    cases c with
    | zero => omega
    | succ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hmod := Nat.div_add_mod (a * b + c - 1) c
  have hlt := Nat.mod_lt (a * b + c - 1) hc
  have hmul : (a * b + c - 1) / c * c = c * ((a * b + c - 1) / c) := Nat.mul_comm _ _
  omega

theorem mulDivFloor_mono_left {a₁ a₂ b c : Nat} (h : a₁ ≤ a₂) :
    mulDivFloor a₁ b c ≤ mulDivFloor a₂ b c := by
  unfold mulDivFloor
  exact Nat.div_le_div_right (Nat.mul_le_mul_right b h)

theorem mulDivFloor_mono_mid {a b₁ b₂ c : Nat} (h : b₁ ≤ b₂) :
    mulDivFloor a b₁ c ≤ mulDivFloor a b₂ c := by
  unfold mulDivFloor
  exact Nat.div_le_div_right (Nat.mul_le_mul_left a h)

theorem mulDivFloor_le_of_mul_le {a b c d : Nat} (hc : c > 0) (h : a * b ≤ d * c) :
    mulDivFloor a b c ≤ d := by
  unfold mulDivFloor
  have hcomm : d * c = c * d := Nat.mul_comm d c
  exact (Nat.div_le_iff_le_mul_add_pred hc).mpr (by omega)

theorem le_mulDivFloor_of_mul_le {a b c d : Nat} (hc : c > 0) (h : d * c ≤ a * b) :
    d ≤ mulDivFloor a b c := by
  unfold mulDivFloor
  exact (Nat.le_div_iff_mul_le hc).mpr h

/-- Fundamental round-trip conservation lemma:
    converting `x` with `mulDivFloor x num den` and converting back with
    `mulDivFloor _ den num` NEVER exceeds `x`. -/
theorem roundTrip_floor_le (x num den : Nat) (hnum : num > 0) :
    mulDivFloor (mulDivFloor x num den) den num ≤ x := by
  apply mulDivFloor_le_of_mul_le hnum
  exact mulDivFloor_mul_le x num den

/-- Ceiling fee is strictly positive for any nonzero amount and nonzero fee rate. -/
theorem feeCeil_pos {amount feeBps : Nat} (ha : amount > 0) (hf : feeBps > 0) :
    feeCeil amount feeBps ≥ 1 := by
  unfold feeCeil mulDivCeil
  have hprod : amount * feeBps ≥ 1 := Nat.mul_pos ha hf
  exact Nat.div_pos (by omega) (by decide)

/-- Floor fee vanishes on small amounts (enabling dust-loop fee bypasses). -/
theorem feeFloor_zero_of_small {amount feeBps : Nat} (h : amount * feeBps < BPS) :
    feeFloor amount feeBps = 0 := by
  unfold feeFloor mulDivFloor
  exact Nat.div_eq_of_lt h

/-- Floor fee output never exceeds the input amount. -/
theorem applyFeeFloor_le (amount feeBps : Nat) :
    applyFeeFloor amount feeBps ≤ amount := by
  unfold applyFeeFloor
  apply mulDivFloor_le_of_mul_le (by decide : BPS > 0)
  have hsub : BPS - feeBps ≤ BPS := Nat.sub_le BPS feeBps
  exact Nat.mul_le_mul_left amount hsub

/-- Subtracting ceiling fee never exceeds `applyFeeFloor` when `feeBps ≤ BPS`. -/
theorem sub_feeCeil_le_applyFeeFloor (amount feeBps : Nat) (hf : feeBps ≤ BPS) :
    amount - feeCeil amount feeBps ≤ applyFeeFloor amount feeBps := by
  unfold feeCeil applyFeeFloor mulDivCeil mulDivFloor
  simp only [BPS]
  have h1 : amount * feeBps ≤ ((amount * feeBps + 10000 - 1) / 10000) * 10000 := by
    have hmod := Nat.div_add_mod (amount * feeBps + 10000 - 1) 10000
    have hlt := Nat.mod_lt (amount * feeBps + 10000 - 1) (by decide : 10000 > 0)
    have hcomm := Nat.mul_comm ((amount * feeBps + 10000 - 1) / 10000) 10000
    omega
  have h2 : amount * (10000 - feeBps) + amount * feeBps = amount * 10000 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hf]
  have h3 : (amount - (amount * feeBps + 10000 - 1) / 10000) * 10000 ≤ amount * (10000 - feeBps) := by
    by_cases hle : (amount * feeBps + 10000 - 1) / 10000 ≤ amount
    · rw [Nat.sub_mul]
      omega
    · have : amount - (amount * feeBps + 10000 - 1) / 10000 = 0 := by omega
      rw [this]
      simp
  exact (Nat.le_div_iff_mul_le (by decide : 10000 > 0)).mpr h3

end SolanaFlashGuard.Core
