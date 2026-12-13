/-!
# Solana Slot, Epoch, and Transaction Context Model

Solana executes transactions inside discrete slots (~400ms), grouped into epochs
(432,000 slots ≈ 2 days). Many Solana-specific DeFi exploits—such as Hylo's epoch-rate
divergence, Jito-bundled epoch-boundary crank races, and same-slot flash-staking—arise
from conflating instruction boundaries, slot boundaries, and epoch boundaries.
-/

namespace SolanaFlashGuard.Core

/-- Standard Solana mainnet slots per epoch. -/
abbrev SLOTS_PER_EPOCH : Nat := 432000

/-- A Solana slot number. -/
abbrev Slot := Nat

/-- A Solana epoch number. -/
abbrev Epoch := Nat

/-- Compute the epoch for a given slot. -/
def slotToEpoch (slot : Slot) : Epoch :=
  slot / SLOTS_PER_EPOCH

/-- Execution context available via Solana sysvars (`Clock` + `Instructions`). -/
structure TxContext where
  slot             : Slot
  instructionIndex : Nat
  deriving DecidableEq, Repr

def TxContext.epoch (ctx : TxContext) : Epoch :=
  slotToEpoch ctx.slot

/-- Two contexts execute within the exact same Solana slot (atomic / Jito bundle window). -/
def sameSlot (c₁ c₂ : TxContext) : Prop :=
  c₁.slot = c₂.slot

/-- Two contexts execute within the same Solana epoch. -/
def sameEpoch (c₁ c₂ : TxContext) : Prop :=
  c₁.epoch = c₂.epoch

theorem sameSlot_implies_sameEpoch {c₁ c₂ : TxContext} (h : sameSlot c₁ c₂) :
    sameEpoch c₁ c₂ := by
  unfold sameEpoch TxContext.epoch
  rw [h]

/-- Predicate asserting an entire sequence of timestamped actions occurs in one slot. -/
def allSameSlot {α : Type} (slotOf : α → Slot) (s : Slot) (xs : List α) : Prop :=
  ∀ x ∈ xs, slotOf x = s

theorem allSameSlot_nil {α : Type} (slotOf : α → Slot) (s : Slot) :
    allSameSlot slotOf s [] := by
  intro _ h
  cases h

theorem allSameSlot_cons {α : Type} {slotOf : α → Slot} {s : Slot} {x : α} {xs : List α}
    (hx : slotOf x = s) (hxs : allSameSlot slotOf s xs) :
    allSameSlot slotOf s (x :: xs) := by
  intro y hy
  cases hy with
  | head => exact hx
  | tail _ hmem => exact hxs y hmem

end SolanaFlashGuard.Core
