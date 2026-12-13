import Model
import Euclid.Obligations

open SolanaFlashGuard.Core Euclid.Obligations

namespace Proofs

/-- FEE-02 PROVED: the withdraw fee never exceeds the gross amount. -/
theorem fee_bounded : FeeBounded Model.valid Model.withdrawFee := by
  intro v amount hv
  unfold Model.withdrawFee
  apply mulDivFloor_le_of_mul_le (by decide : BPS > 0)
  exact Nat.mul_le_mul_left amount (Nat.le_of_lt hv)

/-- FEE-01 DISPROVED: 100 units at 30 bps pay a fee of 0. -/
theorem fee_can_be_zero : FeeNeverZero.Refuted Model.valid Model.withdrawFee :=
  ⟨{ totalAssets := 0, totalShares := 0, feeBps := 30 }, 100,
   by unfold Model.valid; decide, by decide, by decide⟩

/-- SHR-01 DISPROVED: with 1 share outstanding and the balance donated up to 1000,
    a 999-unit deposit mints 0 shares yet all 999 units are taken. -/
theorem zero_share_theft :
    NoZeroShareMint.Refuted Model.valid Model.mintedShares Model.assetsTaken :=
  ⟨{ totalAssets := 1000, totalShares := 1, feeBps := 30 }, 999,
   by unfold Model.valid; decide, by decide, by decide⟩

/-- RT-01 (any state) DISPROVED: an empty-share vault holding a stray balance hands
    that balance to the first depositor — deposit 1, withdraw 1001. -/
theorem round_trip_profit_when_empty :
    RoundTripNoProfit.Refuted Model.valid Model.depositThenWithdraw :=
  ⟨{ totalAssets := 1000, totalShares := 0, feeBps := 0 }, 1,
   by unfold Model.valid; decide, by decide⟩

/-- RT-01 (non-empty vault) PROVED: deposit-then-withdraw never returns more than
    was deposited, for every balance, share supply, fee and amount. -/
theorem round_trip_no_profit :
    RoundTripNoProfit Model.validNonEmpty Model.depositThenWithdraw := by
  intro v x ⟨_, hS, hA⟩
  unfold Model.depositThenWithdraw Model.netOut
  -- net ≤ gross, so it is enough to bound gross
  apply Nat.le_trans (Nat.sub_le _ _)
  unfold Model.grossOut Model.afterDeposit Model.mintedShares
  have hne : ¬ v.totalShares = 0 := by omega
  simp only [hne, ↓reduceIte]
  -- m = shares minted; goal: m * (A + x) / (S + m) ≤ x
  apply mulDivFloor_le_of_mul_le (by omega)
  have hmA : mulDivFloor x v.totalShares v.totalAssets * v.totalAssets ≤ x * v.totalShares :=
    mulDivFloor_mul_le x v.totalShares v.totalAssets
  rw [Nat.mul_add, Nat.mul_add]
  have hcomm : mulDivFloor x v.totalShares v.totalAssets * x
      = x * mulDivFloor x v.totalShares v.totalAssets := Nat.mul_comm _ _
  omega

end Proofs
