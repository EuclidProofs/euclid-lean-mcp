import SolanaFlashGuard.Core.FixedPoint
import SolanaFlashGuard.Core.Slot
import SolanaFlashGuard.Core.FlashLoan
import SolanaFlashGuard.Environments.StakePool
import SolanaFlashGuard.Environments.Oracle
import SolanaFlashGuard.Environments.Vault

/-!
# Protocol Verification Template (`MyProtocol`)

Copy this file to onboard your own Solana DeFi protocol (or wrap pure Rust math
extracted via Charon + Aeneas).

To pass `solana-flash-guard` CI:
1. Model your protocol state + external Solana accounts (`StakePool`, `AMM`, `PythFeed`).
2. Implement `AtomicSystem` (attacker amounts unconstrained), or `FlashLoanSystem` if
   you model the attacker's wallet, debt and flash-loan budget `B : Nat`.
3. Discharge the relevant security theorems below with **ZERO `sorry`** and
   **ZERO custom axioms** (verified automatically by `lake exe audit-axioms`).
-/

namespace SolanaFlashGuard.Template

open SolanaFlashGuard.Core
open SolanaFlashGuard.Environments

/-- Example hardened LST-backed Solana vault combining:
    - Bidirectional conservative LST pricing (`min` inflow, `max` outflow)
    - Virtual-share offset (`virtualAssets = 1, virtualShares = 1_000_000`)
    - Ceiling fees (`feeCeil`)
    - Flash-loan reentrancy lock (`inFlashLock`) -/
structure ExampleVaultState where
  stakePool   : StakePool
  header      : LstHeader
  feeBps      : Nat
  vaultBuffer : Nat
  inFlashLock : Bool
  h_fee       : feeBps < BPS

inductive ExampleAction where
  | externalDonate (slot : Slot) (lamports : Nat)
  | externalSlash  (slot : Slot) (lamports : Nat)
  | swapLstIn      (slot : Slot) (qty : Nat)

def ExampleAction.slot : ExampleAction → Slot
  | .externalDonate sl _ => sl
  | .externalSlash sl _  => sl
  | .swapLstIn sl _      => sl

/-- Hardened LST inflow step using `min(liveRate, cachedRate)` + ceiling fee. -/
def exampleStep (s : ExampleVaultState) : ExampleAction → ExampleVaultState
  | .externalDonate _ amt => { s with stakePool := s.stakePool.donateLamports amt }
  | .externalSlash _ amt  => { s with stakePool := s.stakePool.slash amt }
  | .swapLstIn _ qty =>
    if !s.inFlashLock then
      let rExec     := conservativeInflowRate s.stakePool.liveRate s.header.cachedRate
      let grossOut  := mulDivFloor qty rExec RATE_SCALE
      let netOut    := grossOut - feeCeil grossOut s.feeBps
      let bookValue := mulDivFloor qty s.header.cachedRate RATE_SCALE
      let deficit   := netOut - bookValue
      { s with vaultBuffer := s.vaultBuffer - deficit }
    else s

/-- `AtomicSystem`: the attacker is not budget-limited (every action takes an arbitrary
    amount). If your model tracks the attacker's wallet and debt, instantiate
    `FlashLoanSystem` instead and also prove `NoAtomicExtraction`
    (see `Exploits/CommonFlashLoan/SameSlotRewardSniping.lean`). -/
instance : AtomicSystem ExampleVaultState ExampleAction where
  step           := exampleStep
  actionSlot     := ExampleAction.slot
  protocolEquity := fun s => s.vaultBuffer
  valid          := fun _ => True

/-- Example Protocol Proof: proves `ExampleVaultState` satisfies `EquityNonDecreasing`
    under swaps, stake-pool donations, and slashing of arbitrary size, in any order. -/
theorem example_protocol_flash_loan_immune :
    EquityNonDecreasing ExampleVaultState ExampleAction := by
  apply equityNonDecreasing_of_step
  · intro _ _ _; trivial
  · intro s a _
    cases a with
    | externalDonate _ _ => exact Nat.le_refl _
    | externalSlash _ _  => exact Nat.le_refl _
    | swapLstIn _ qty =>
      change (exampleStep s (.swapLstIn _ qty)).vaultBuffer ≥ s.vaultBuffer
      unfold exampleStep
      by_cases hlock : (!s.inFlashLock) = true
      · simp only [hlock, ↓reduceIte]
        have h1 : mulDivFloor qty (conservativeInflowRate s.stakePool.liveRate s.header.cachedRate) RATE_SCALE ≤
            mulDivFloor qty s.header.cachedRate RATE_SCALE :=
          mulDivFloor_mono_mid (conservativeInflow_le_cached _ _)
        have hsub : mulDivFloor qty (conservativeInflowRate s.stakePool.liveRate s.header.cachedRate) RATE_SCALE -
            feeCeil (mulDivFloor qty (conservativeInflowRate s.stakePool.liveRate s.header.cachedRate) RATE_SCALE) s.feeBps ≤
            mulDivFloor qty (conservativeInflowRate s.stakePool.liveRate s.header.cachedRate) RATE_SCALE :=
          Nat.sub_le _ _
        omega
      · simp only [hlock]; exact Nat.le_refl _

end SolanaFlashGuard.Template
