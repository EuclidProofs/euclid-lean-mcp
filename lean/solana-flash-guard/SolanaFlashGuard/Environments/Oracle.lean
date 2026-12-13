import SolanaFlashGuard.Core.FixedPoint
import SolanaFlashGuard.Core.Slot

/-!
# Solana Oracle Models (Dual-Rate, Pyth / Switchboard, and Conservative Envelopes)

Models the two primary oracle patterns on Solana:
1. **Dual-Rate LST Oracles** (live stake-pool rate vs. epoch-cached `LstHeader`),
   with bidirectional conservative pricing combinators (`inflowRate = min`,
   `outflowRate = max`).
2. **Pyth / Switchboard Price Feeds** with explicit `price`, `conf` (confidence
   interval), and `publishSlot` staleness validation.
-/

namespace SolanaFlashGuard.Environments

open SolanaFlashGuard.Core

/-- Cached LST pricing header stored on-chain (e.g. Hylo's `LstHeader`). -/
structure LstHeader where
  cachedRate  : Nat
  cachedEpoch : Epoch
  deriving DecidableEq, Repr

/-- Conservative inflow valuation: NEVER pay more than the minimum of live and cached rates. -/
def conservativeInflowRate (liveRate cachedRate : Nat) : Nat :=
  min liveRate cachedRate

/-- Conservative outflow valuation: NEVER charge less than the maximum of live and cached rates. -/
def conservativeOutflowRate (liveRate cachedRate : Nat) : Nat :=
  max liveRate cachedRate

theorem conservativeInflow_le_live (live cached : Nat) :
    conservativeInflowRate live cached ≤ live := Nat.min_le_left live cached

theorem conservativeInflow_le_cached (live cached : Nat) :
    conservativeInflowRate live cached ≤ cached := Nat.min_le_right live cached

theorem live_le_conservativeOutflow (live cached : Nat) :
    live ≤ conservativeOutflowRate live cached := Nat.le_max_left live cached

theorem cached_le_conservativeOutflow (live cached : Nat) :
    cached ≤ conservativeOutflowRate live cached := Nat.le_max_right live cached

/-- Bidirectional envelope: conservative inflow rate NEVER exceeds conservative outflow rate. -/
theorem conservativeInflow_le_outflow (live cached : Nat) :
    conservativeInflowRate live cached ≤ conservativeOutflowRate live cached :=
  Nat.le_trans (Nat.min_le_left live cached) (Nat.le_max_left live cached)

/-- Pyth / Switchboard style price feed account on Solana. -/
structure PythFeed where
  price       : Nat
  conf        : Nat
  publishSlot : Slot
  deriving DecidableEq, Repr

/-- Standard Solana Pyth safety gate: nonzero price, fresh slot, tight confidence interval. -/
def PythFeed.isValid (feed : PythFeed) (currentSlot maxStaleness maxConfBps : Nat) : Prop :=
  feed.price > 0 ∧
  feed.publishSlot ≤ currentSlot ∧
  currentSlot - feed.publishSlot ≤ maxStaleness ∧
  feed.conf * BPS ≤ feed.price * maxConfBps

/-- Lower bound of Pyth confidence band (used when valuing collateral inflows). -/
def PythFeed.lowerBound (feed : PythFeed) : Nat :=
  feed.price - feed.conf

/-- Upper bound of Pyth confidence band (used when valuing debt / collateral outflows). -/
def PythFeed.upperBound (feed : PythFeed) : Nat :=
  feed.price + feed.conf

theorem PythFeed.lower_le_upper (feed : PythFeed) :
    feed.lowerBound ≤ feed.upperBound := by
  unfold lowerBound upperBound
  omega

end SolanaFlashGuard.Environments
