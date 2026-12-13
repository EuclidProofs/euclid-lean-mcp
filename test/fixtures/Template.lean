import Model
import Euclid.Obligations

open SolanaFlashGuard.Core SolanaFlashGuard.Environments SolanaFlashGuard.Template
open SolanaFlashGuard.Exploits.CommonFlashLoan Euclid.Obligations

namespace Proofs.Template

/-! ### FL-01 on the library's template model (an `AtomicSystem`) -/

theorem equity_safe : EquitySafe ExampleVaultState ExampleAction :=
  example_protocol_flash_loan_immune

theorem valid_inhabited : ValidInhabited ExampleVaultState ExampleAction :=
  ⟨{ stakePool := { totalLamports := 0, poolTokenSupply := 1, lastUpdateEpoch := 0, h_supply_pos := by decide }
     header := { cachedRate := 0, cachedEpoch := 0 }
     feeBps := 0, vaultBuffer := 0, inFlashLock := false, h_fee := by decide }, trivial⟩

/-- In the template model no action ever changes `vaultBuffer`. -/
theorem equity_never_moves : EquityResponsive.Refuted ExampleVaultState ExampleAction := by
  intro s a
  apply Nat.le_antisymm
  · cases a with
    | externalDonate _ _ => exact Nat.le_refl _
    | externalSlash _ _ => exact Nat.le_refl _
    | swapLstIn _ qty =>
      change (exampleStep s (.swapLstIn _ qty)).vaultBuffer ≤ s.vaultBuffer
      unfold exampleStep
      by_cases hlock : (!s.inFlashLock) = true
      · simp only [hlock, ↓reduceIte]
        exact Nat.sub_le _ _
      · simp only [hlock]
        exact Nat.le_refl _
  · exact equity_safe s (ExampleAction.slot a) [a] trivial (by
      intro x hx
      have : x = a := by simpa using hx
      subst this; rfl)

/-! ### FL-02 on the library's staking model (a `FlashLoanSystem`) -/

theorem no_extraction : NoExtraction GatedStakeState StakeAction :=
  gated_stake_no_atomic_extraction

theorem stake_valid_inhabited : ValidInhabited GatedStakeState StakeAction :=
  ⟨{ currentSlot := 0, honestStake := 0, rewardPool := 0, attackerWallet := 0, attackerDebt := 0,
     attackerStake := 0, lastDepositSlot := 0 }, rfl⟩

/-- A claim one slot after staking pays a reward, so the model can express extraction. -/
theorem wealth_responsive : WealthResponsive GatedStakeState StakeAction :=
  ⟨{ currentSlot := 0, honestStake := 5, rewardPool := 10, attackerWallet := 0, attackerDebt := 0,
     attackerStake := 5, lastDepositSlot := 0 }, .claim 1, by decide⟩

end Proofs.Template
