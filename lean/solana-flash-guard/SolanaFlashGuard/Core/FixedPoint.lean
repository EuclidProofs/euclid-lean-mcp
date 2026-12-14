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

/-- `u64::MAX` (`2^64 - 1`). -/
abbrev U64_MAX : Nat := 18446744073709551615

/-- `u128::MAX` (`2^128 - 1`). -/
abbrev U128_MAX : Nat := 340282366920938463463374607431768211455

/-- Exact integer floor of `(a * b) / c`. Returns `0` when `c = 0`. -/
def mulDivFloor (a b c : Nat) : Nat :=
  (a * b) / c

/-- Exact integer ceiling of `(a * b) / c`. Returns `0` when `c = 0`. -/
def mulDivCeil (a b c : Nat) : Nat :=
  if c = 0 then 0 else (a * b + c - 1) / c

/-- Checked addition capped at `maxVal` (`none` on overflow). -/
def checkedAdd (maxVal a b : Nat) : Option Nat :=
  if a + b ≤ maxVal then some (a + b) else none

/-- Checked subtraction (`none` on underflow `b > a`). -/
def checkedSub (a b : Nat) : Option Nat :=
  if b ≤ a then some (a - b) else none

/-- Checked multiplication capped at `maxVal` (`none` on overflow). -/
def checkedMul (maxVal a b : Nat) : Option Nat :=
  if a * b ≤ maxVal then some (a * b) else none

/-- Checked floor division (`none` on division by zero). -/
def checkedDiv (a b : Nat) : Option Nat :=
  if b = 0 then none else some (a / b)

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
  have hne : c ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  apply Nat.div_le_div_right
  omega

theorem mulDivFloor_mul_le (a b c : Nat) :
    mulDivFloor a b c * c ≤ a * b := by
  unfold mulDivFloor
  exact Nat.div_mul_le_self (a * b) c

theorem le_mulDivCeil_mul (a b c : Nat) (hc : c > 0) :
    a * b ≤ mulDivCeil a b c * c := by
  unfold mulDivCeil
  have hne : c ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hmod := Nat.div_add_mod (a * b + c - 1) c
  have hlt := Nat.mod_lt (a * b + c - 1) hc
  have hmul : (a * b + c - 1) / c * c = c * ((a * b + c - 1) / c) := Nat.mul_comm _ _
  omega

theorem mulDivCeil_eq_of_pos (a b c : Nat) (hc : c > 0) :
    mulDivCeil a b c = (a * b + c - 1) / c := by
  unfold mulDivCeil
  have hne : c ≠ 0 := by omega
  simp only [hne, ↓reduceIte]

theorem mulDivCeil_pos {a b c : Nat} (ha : a > 0) (hb : b > 0) (hc : c > 0) :
    mulDivCeil a b c ≥ 1 := by
  rw [mulDivCeil_eq_of_pos a b c hc]
  have hprod : a * b ≥ 1 := Nat.mul_pos ha hb
  exact Nat.div_pos (by omega) hc

theorem mulDivCeil_mono_left {a₁ a₂ b c : Nat} (h : a₁ ≤ a₂) :
    mulDivCeil a₁ b c ≤ mulDivCeil a₂ b c := by
  unfold mulDivCeil
  split
  · exact Nat.le_refl 0
  · apply Nat.div_le_div_right
    have hm : a₁ * b ≤ a₂ * b := Nat.mul_le_mul_right b h
    omega

theorem mulDivCeil_mono_mid {a b₁ b₂ c : Nat} (h : b₁ ≤ b₂) :
    mulDivCeil a b₁ c ≤ mulDivCeil a b₂ c := by
  unfold mulDivCeil
  split
  · exact Nat.le_refl 0
  · apply Nat.div_le_div_right
    have hm : a * b₁ ≤ a * b₂ := Nat.mul_le_mul_left a h
    omega

theorem mulDivCeil_le_of_mul_le {a b c d : Nat} (hc : c > 0) (h : a * b ≤ d * c) :
    mulDivCeil a b c ≤ d := by
  rw [mulDivCeil_eq_of_pos a b c hc]
  have hcomm : d * c = c * d := Nat.mul_comm d c
  exact (Nat.div_le_iff_le_mul_add_pred hc).mpr (by omega)

theorem mulDivFloor_self (a c : Nat) (hc : c > 0) :
    mulDivFloor a c c = a := by
  unfold mulDivFloor
  exact Nat.mul_div_cancel a hc

theorem mulDivFloor_eq_zero_of_lt {a b c : Nat} (h : a * b < c) :
    mulDivFloor a b c = 0 := by
  unfold mulDivFloor
  exact Nat.div_eq_of_lt h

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
    feeCeil amount feeBps ≥ 1 :=
  mulDivCeil_pos ha hf (by decide : BPS > 0)

/-- Ceiling fee never exceeds the input amount when `feeBps ≤ BPS`. -/
theorem feeCeil_le {amount feeBps : Nat} (hf : feeBps ≤ BPS) :
    feeCeil amount feeBps ≤ amount := by
  unfold feeCeil
  apply mulDivCeil_le_of_mul_le (by decide : BPS > 0)
  exact Nat.mul_le_mul_left amount hf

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

theorem checkedAdd_eq_some {maxVal a b r : Nat} (h : checkedAdd maxVal a b = some r) :
    a + b ≤ maxVal ∧ r = a + b := by
  unfold checkedAdd at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

theorem checkedSub_eq_some {a b r : Nat} (h : checkedSub a b = some r) :
    b ≤ a ∧ r = a - b := by
  unfold checkedSub at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

theorem checkedMul_eq_some {maxVal a b r : Nat} (h : checkedMul maxVal a b = some r) :
    a * b ≤ maxVal ∧ r = a * b := by
  unfold checkedMul at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

theorem checkedDiv_eq_some {a b r : Nat} (h : checkedDiv a b = some r) :
    b > 0 ∧ r = a / b := by
  unfold checkedDiv at h
  split at h
  · cases h
  · cases h; exact ⟨by omega, rfl⟩

end SolanaFlashGuard.Core
