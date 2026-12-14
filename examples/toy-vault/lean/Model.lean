import SolanaFlashGuard

/-!
# Model of `toy-vault` (examples/toy-vault/program/src/lib.rs)

Each definition mirrors one expression of the Rust source. `Nat` stands in for the
`u128` intermediates; none of the modelled expressions can overflow `u128` for `u64`
inputs, so overflow reverts are not modelled. Note also that when `totalShares > 0`
and `totalAssets = 0`, Rust panics on division by zero (line 24) while Lean `mulDivFloor`
returns `0`; none of the modelled theorems rely on that case.
-/

open SolanaFlashGuard.Core

namespace Model

/-- On-chain state read by `deposit` / `withdraw`.
    `totalAssets` is the live vault token balance — anyone can raise it by a direct
    transfer, so it is NOT tied to `totalShares` by any invariant. -/
structure Vault where
  totalAssets : Nat
  totalShares : Nat
  feeBps      : Nat

/-- The only thing the program guarantees about its own state (`initialize` check). -/
def valid (v : Vault) : Prop := v.feeBps < BPS

/-- A vault that already has depositors and a non-empty balance. -/
def validNonEmpty (v : Vault) : Prop :=
  v.feeBps < BPS ∧ v.totalShares > 0 ∧ v.totalAssets > 0

/-- `deposit`: `shares` (lib.rs, `let shares = if total_shares == 0 …`). -/
def mintedShares (v : Vault) (assets : Nat) : Nat :=
  if v.totalShares = 0 then assets else mulDivFloor assets v.totalShares v.totalAssets

/-- `deposit`: tokens moved from the user — always the full `assets`. -/
def assetsTaken (_ : Vault) (assets : Nat) : Nat := assets

/-- `withdraw`: `fee = gross * fee_bps / BPS` (floor). -/
def withdrawFee (v : Vault) (gross : Nat) : Nat := mulDivFloor gross v.feeBps BPS

/-- `withdraw`: `gross = shares * total_assets / total_shares` (floor). -/
def grossOut (v : Vault) (shares : Nat) : Nat :=
  mulDivFloor shares v.totalAssets v.totalShares

/-- `withdraw`: `net = gross - fee`. -/
def netOut (v : Vault) (shares : Nat) : Nat :=
  grossOut v shares - withdrawFee v (grossOut v shares)

/-- State after a `deposit` of `assets`. -/
def afterDeposit (v : Vault) (assets : Nat) : Vault :=
  { v with totalAssets := v.totalAssets + assets
           totalShares := v.totalShares + mintedShares v assets }

/-- Deposit `assets`, then immediately withdraw the shares just minted. -/
def depositThenWithdraw (v : Vault) (assets : Nat) : Nat :=
  netOut (afterDeposit v assets) (mintedShares v assets)

end Model
