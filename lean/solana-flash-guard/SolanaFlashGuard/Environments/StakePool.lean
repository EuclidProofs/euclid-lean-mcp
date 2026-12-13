import SolanaFlashGuard.Core.FixedPoint
import SolanaFlashGuard.Core.Slot

/-!
# Hostile SPL / Sanctum Stake Pool Environment

Models a Solana liquid staking pool (e.g. `hyloSOL`, `jitoSOL`, `mSOL`, Sanctum LSTs)
with **adversarial** external transitions:
1. `donateLamports`: ANY wallet can transfer SOL directly into the stake pool reserve
   without minting pool tokens, immediately spiking `liveRate`.
2. `accrueEpochRewards`: At a Solana epoch boundary (`slot % 432000 == 0`), staking yield
   increases `totalLamports` before downstream protocols crank their cached `LstHeader`.
3. `slash`: Validator slashing or depeg drops `totalLamports` below the cached epoch rate.

Crucially, this module contains **ZERO axioms** assuming `liveRate` stays close to
a cached rate—any proof must survive arbitrary `donateLamports` and `slash` events.
-/

namespace SolanaFlashGuard.Environments

open SolanaFlashGuard.Core

/-- State of an external Solana liquid staking pool (SPL Stake Pool / Sanctum). -/
structure StakePool where
  totalLamports   : Nat
  poolTokenSupply : Nat
  lastUpdateEpoch : Epoch
  h_supply_pos    : poolTokenSupply > 0

/-- Live exchange rate (lamports per `RATE_SCALE` units of LST). -/
def StakePool.liveRate (sp : StakePool) : Nat :=
  mulDivFloor sp.totalLamports RATE_SCALE sp.poolTokenSupply

/-- Permissionless SOL transfer directly into the stake pool reserve (donation attack).
    Increases `totalLamports` WITHOUT increasing `poolTokenSupply`. -/
def StakePool.donateLamports (sp : StakePool) (delta : Nat) : StakePool :=
  { sp with totalLamports := sp.totalLamports + delta }

/-- Epoch staking rewards credited at an epoch boundary. -/
def StakePool.accrueEpochRewards (sp : StakePool) (rewardLamports : Nat) (newEpoch : Epoch) :
    StakePool :=
  { sp with
    totalLamports   := sp.totalLamports + rewardLamports
    lastUpdateEpoch := newEpoch }

/-- Slashing / reserve loss event reducing backing lamports. -/
def StakePool.slash (sp : StakePool) (lossLamports : Nat) : StakePool :=
  { sp with totalLamports := sp.totalLamports - lossLamports }

/-- Fundamental adversarial property: a permissionless donation can push `liveRate`
    strictly above ANY target threshold `target`. -/
theorem StakePool.donate_exceeds_any_rate (sp : StakePool) (target : Nat) :
    ∃ delta : Nat, (sp.donateLamports delta).liveRate > target := by
  refine ⟨(target + 1) * sp.poolTokenSupply, ?_⟩
  unfold StakePool.liveRate StakePool.donateLamports mulDivFloor
  dsimp only
  have hpos : sp.poolTokenSupply > 0 := sp.h_supply_pos
  have hscale : RATE_SCALE ≥ 1 := by decide
  have hmul : (target + 1) * sp.poolTokenSupply ≤
      (sp.totalLamports + (target + 1) * sp.poolTokenSupply) * RATE_SCALE := by
    have h1 : (target + 1) * sp.poolTokenSupply ≤
        sp.totalLamports + (target + 1) * sp.poolTokenSupply := Nat.le_add_left _ _
    have h2 : sp.totalLamports + (target + 1) * sp.poolTokenSupply ≤
        (sp.totalLamports + (target + 1) * sp.poolTokenSupply) * RATE_SCALE := by
      simpa using Nat.mul_le_mul_left (sp.totalLamports + (target + 1) * sp.poolTokenSupply) hscale
    exact Nat.le_trans h1 h2
  have hge : target + 1 ≤
      (sp.totalLamports + (target + 1) * sp.poolTokenSupply) * RATE_SCALE / sp.poolTokenSupply :=
    (Nat.le_div_iff_mul_le hpos).mpr hmul
  omega

/-- Donation strictly never lowers the live rate. -/
theorem StakePool.donate_mono (sp : StakePool) (delta : Nat) :
    sp.liveRate ≤ (sp.donateLamports delta).liveRate := by
  unfold StakePool.liveRate StakePool.donateLamports
  exact mulDivFloor_mono_left (Nat.le_add_right _ _)

/-- Slashing can drop the live rate to `0`. -/
theorem StakePool.slash_can_zero (sp : StakePool) :
    (sp.slash sp.totalLamports).liveRate = 0 := by
  unfold StakePool.liveRate StakePool.slash mulDivFloor
  simp

end SolanaFlashGuard.Environments
