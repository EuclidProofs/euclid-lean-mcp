import SolanaFlashGuard.Core.FixedPoint

/-!
# Hostile Tokenized SPL Vault Environment (ERC-4626 / Solana Yield Vault)

Models a Solana share-based vault (`totalAssets` in vault ATA, `totalShares` of LP mint)
including:
- Permissionless SPL token transfer directly into the vault ATA (`donateAssets`)
- Configurable virtual offsets (`virtualAssets`, `virtualShares`) to defend against
  first-depositor share inflation attacks.
-/

namespace SolanaFlashGuard.Environments

open SolanaFlashGuard.Core

/-- Tokenized vault state with optional OpenZeppelin-style virtual offset protection. -/
structure TokenVault where
  totalAssets   : Nat
  totalShares   : Nat
  virtualAssets : Nat := 0
  virtualShares : Nat := 0
  deriving DecidableEq, Repr

/-- Permissionless SPL transfer directly to the vault's token account (donation). -/
def TokenVault.donateAssets (v : TokenVault) (amount : Nat) : TokenVault :=
  { v with totalAssets := v.totalAssets + amount }

/-- Shares minted for depositing `assets` (rounded DOWN against the depositor).
    Falls back to 1:1 (`assets`) only when both `effAssets = 0` and `effShares = 0`;
    returns `0` if `effAssets = 0` while shares/virtualShares already exist. -/
def TokenVault.previewDeposit (v : TokenVault) (assets : Nat) : Nat :=
  let effAssets := v.totalAssets + v.virtualAssets
  let effShares := v.totalShares + v.virtualShares
  if effAssets = 0 then
    if effShares = 0 then assets else 0
  else mulDivFloor assets effShares effAssets

/-- Assets returned for redeeming `shares` (rounded DOWN against the redeemer). -/
def TokenVault.previewRedeem (v : TokenVault) (shares : Nat) : Nat :=
  let effAssets := v.totalAssets + v.virtualAssets
  let effShares := v.totalShares + v.virtualShares
  if effShares = 0 then 0
  else mulDivFloor shares effAssets effShares

/-- Apply a deposit of `assets` tokens, returning `(updatedVault, mintedShares)`. -/
def TokenVault.deposit (v : TokenVault) (assets : Nat) : TokenVault × Nat :=
  let shares := v.previewDeposit assets
  ({ v with
     totalAssets := v.totalAssets + assets
     totalShares := v.totalShares + shares }, shares)

/-- Apply a redemption of `shares`, returning `(updatedVault, redeemedAssets)`.
    No-op (`(v, 0)`) if `shares > v.totalShares`. -/
def TokenVault.redeem (v : TokenVault) (shares : Nat) : TokenVault × Nat :=
  if shares ≤ v.totalShares then
    let assets := v.previewRedeem shares
    ({ v with
       totalAssets := v.totalAssets - assets
       totalShares := v.totalShares - shares }, assets)
  else
    (v, 0)

/-- Fundamental vault conservation: an immediate deposit → redeem round-trip
    NEVER returns more assets than deposited (for any `assets`, any vault state). -/
theorem TokenVault.deposit_redeem_roundTrip_le (v : TokenVault) (assets : Nat)
    (h_nonempty : v.totalAssets + v.virtualAssets > 0)
    (h_shares_pos : v.totalShares + v.virtualShares > 0) :
    let (v₁, minted) := v.deposit assets
    v₁.previewRedeem minted ≤ assets := by
  dsimp only [deposit, previewDeposit, previewRedeem]
  have hneA : v.totalAssets + v.virtualAssets ≠ 0 := by omega
  simp only [hneA, ↓reduceIte]
  let A := v.totalAssets + v.virtualAssets
  let S := v.totalShares + v.virtualShares
  let m := mulDivFloor assets S A
  have hS' : v.totalShares + m + v.virtualShares = S + m := by omega
  have hA' : v.totalAssets + assets + v.virtualAssets = A + assets := by omega
  change (if v.totalShares + m + v.virtualShares = 0 then 0
          else mulDivFloor m (v.totalAssets + assets + v.virtualAssets)
                 (v.totalShares + m + v.virtualShares)) ≤ assets
  rw [hS', hA']
  have hSm_pos : S + m > 0 := by omega
  have hneSm : S + m ≠ 0 := by omega
  simp only [hneSm, ↓reduceIte]
  apply mulDivFloor_le_of_mul_le hSm_pos
  have hmA : m * A ≤ assets * S := mulDivFloor_mul_le assets S A
  have h1 : m * (A + assets) = m * A + m * assets := Nat.mul_add m A assets
  have h2 : assets * (S + m) = assets * S + assets * m := Nat.mul_add assets S m
  have hcomm : m * assets = assets * m := Nat.mul_comm m assets
  omega

end SolanaFlashGuard.Environments
