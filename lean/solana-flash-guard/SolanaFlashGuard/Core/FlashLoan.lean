import SolanaFlashGuard.Core.Slot

/-!
# Atomic Adversary Framework

Two levels of model, so that a model can only state what it actually represents.

## `AtomicSystem` — unconstrained attacker capital

The protocol and its mutable external environment (stake pools, AMMs, oracles, …) as a
state machine. Actions carry their amounts as plain `Nat` parameters and nothing checks
them against an attacker balance, so the adversary can move **any** amount in **any**
order: every flash-loan size is already covered, without a budget parameter.
Security is stated on the protocol side: `EquityNonDecreasing`.

## `FlashLoanSystem` — explicit attacker wallet, debt and budget

Extends `AtomicSystem` for models that track the attacker: `attackerWealth` is wallet +
positions − debt, and `withFlashLoan s B` credits wallet and debt by `B`. Use it when
actions ARE limited by the attacker's balance, so the budget `B` changes what the
attacker can do. Security is stated on the attacker side: `NoAtomicExtraction`.

Do not instantiate `FlashLoanSystem` with a constant `attackerWealth` or an identity
`withFlashLoan`: `NoAtomicExtraction` would then hold trivially and mean nothing. Use
`AtomicSystem` instead.
-/

namespace SolanaFlashGuard.Core

/-- A Solana protocol paired with its mutable external environment, as a state machine
    driven by an adversary whose capital is unconstrained (action amounts are arbitrary). -/
class AtomicSystem (State : Type) (Action : Type) where
  /-- Single atomic step (protocol instruction OR external environment mutation). -/
  step : State → Action → State
  /-- Slot in which an action executes. -/
  actionSlot : Action → Slot
  /-- Protocol's net solvency / LP equity denominated in a consistent numeraire.
      **Warning:** Because this returns `Nat`, modeling equity as `assets - liabilities`
      from a zero-surplus state (`assets = liabilities`) can mask insolvency via
      saturating `Nat` subtraction (clamping deficits to `0`). For signed solvency
      (`assets + debt ≥ deposits`), use an explicit invariant (`INV-01` /
      `InvariantPreserved`) or `FlashLoanSystem` (`FL-02`). -/
  protocolEquity : State → Nat
  /-- Valid / well-formed initial protocol state invariant. -/
  valid : State → Prop

/-- An `AtomicSystem` that also tracks the attacker's own balance sheet, so that a
    flash-loan budget is a real quantity in the model. -/
class FlashLoanSystem (State : Type) (Action : Type)
    extends AtomicSystem State Action where
  /-- Attacker's total net wealth (wallet + positions minus flash-loan debt). -/
  attackerWealth : State → Int
  /-- Inject a flash-loan budget `B`: credited to wallet AND debt equally, so net wealth
      is unchanged while liquid capital grows by `B`. -/
  withFlashLoan : State → Nat → State

/-- Execute an atomic sequence of actions (single tx or Jito same-slot bundle). -/
def execBundle {State Action : Type} [sys : AtomicSystem State Action]
    (s : State) (bundle : List Action) : State :=
  bundle.foldl sys.step s

theorem execBundle_nil {State Action : Type} [AtomicSystem State Action] (s : State) :
    execBundle s ([] : List Action) = s := rfl

theorem execBundle_cons {State Action : Type} [AtomicSystem State Action]
    (s : State) (a : Action) (rest : List Action) :
    execBundle s (a :: rest) = execBundle (AtomicSystem.step s a) rest := rfl

theorem execBundle_append {State Action : Type} [AtomicSystem State Action]
    (s : State) (b₁ b₂ : List Action) :
    execBundle s (b₁ ++ b₂) = execBundle (execBundle s b₁) b₂ := by
  induction b₁ generalizing s with
  | nil => rfl
  | cons a rest ih => exact ih (AtomicSystem.step s a)

/-- Master Security Property 1 (protocol side): no same-slot sequence of actions, of any
    length and with any amounts, can reduce protocol equity / LP backing. -/
def EquityNonDecreasing (State Action : Type) [sys : AtomicSystem State Action] : Prop :=
  ∀ (s : State) (slot : Slot) (bundle : List Action),
    sys.valid s →
    allSameSlot sys.actionSlot slot bundle →
    sys.protocolEquity (execBundle s bundle) ≥ sys.protocolEquity s

/-- Master Security Property 2 (attacker side): with any flash-loan budget `B`, no
    same-slot sequence of actions can increase the attacker's net wealth. -/
def NoAtomicExtraction (State Action : Type) [sys : FlashLoanSystem State Action] : Prop :=
  ∀ (s : State) (B : Nat) (slot : Slot) (bundle : List Action),
    sys.valid s →
    allSameSlot sys.actionSlot slot bundle →
    let s₀ := sys.withFlashLoan s B
    sys.attackerWealth (execBundle s₀ bundle) ≤ sys.attackerWealth s₀

/-- Constructive Exploit Witness: proves a protocol is concretely vulnerable to a
    same-slot flash-loan attack that yields strictly positive attacker profit. -/
structure FlashLoanExploit (State Action : Type) [sys : FlashLoanSystem State Action] where
  initState    : State
  flashBudget  : Nat
  slot         : Slot
  bundle       : List Action
  h_valid      : sys.valid initState
  h_same_slot  : allSameSlot sys.actionSlot slot bundle
  h_profitable :
    let s₀ := sys.withFlashLoan initState flashBudget
    sys.attackerWealth (execBundle s₀ bundle) > sys.attackerWealth s₀

/-- Inductive lifting lemma: if every single valid step preserves validity and never
    decreases protocol equity, then NO same-slot bundle of ANY length can decrease
    protocol equity. -/
theorem equityNonDecreasing_of_step
    {State Action : Type} [sys : AtomicSystem State Action]
    (h_step_valid  : ∀ s a, sys.valid s → sys.valid (sys.step s a))
    (h_step_equity : ∀ s a, sys.valid s → sys.protocolEquity (sys.step s a) ≥ sys.protocolEquity s) :
    EquityNonDecreasing State Action := by
  intro s slot bundle hvalid _
  suffices ∀ (st : State) (bs : List Action),
      sys.valid st → sys.protocolEquity (execBundle st bs) ≥ sys.protocolEquity st by
    exact this s bundle hvalid
  intro st bs hst
  induction bs generalizing st with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    have hnext_valid := h_step_valid st a hst
    have hstep := h_step_equity st a hst
    have hrest := ih (sys.step st a) hnext_valid
    exact Nat.le_trans hstep hrest

/-- In a `FlashLoanSystem`, equity safety holds from the funded state for every budget,
    provided funding the attacker keeps the state valid. -/
theorem EquityNonDecreasing.withFlashLoan
    {State Action : Type} [sys : FlashLoanSystem State Action]
    (h : EquityNonDecreasing State Action)
    (h_flash_valid : ∀ s B, sys.valid s → sys.valid (sys.withFlashLoan s B))
    (s : State) (B : Nat) (slot : Slot) (bundle : List Action)
    (hvalid : sys.valid s) (hslot : allSameSlot sys.actionSlot slot bundle) :
    sys.protocolEquity (execBundle (sys.withFlashLoan s B) bundle) ≥
      sys.protocolEquity (sys.withFlashLoan s B) :=
  h (sys.withFlashLoan s B) slot bundle (h_flash_valid s B hvalid) hslot

/-- Inductive lifting lemma for attacker wealth: if every single valid step preserves
    validity and never increases attacker net wealth, then NO flash-loan bundle of
    any size or length can extract net value. -/
theorem noAtomicExtraction_of_step
    {State Action : Type} [sys : FlashLoanSystem State Action]
    (h_flash_valid : ∀ s B, sys.valid s → sys.valid (sys.withFlashLoan s B))
    (h_step_valid  : ∀ s a, sys.valid s → sys.valid (sys.step s a))
    (h_step_wealth : ∀ s a, sys.valid s → sys.attackerWealth (sys.step s a) ≤ sys.attackerWealth s) :
    NoAtomicExtraction State Action := by
  intro s B slot bundle hvalid _
  have h0 : sys.valid (sys.withFlashLoan s B) := h_flash_valid s B hvalid
  suffices ∀ (st : State) (bs : List Action),
      sys.valid st → sys.attackerWealth (execBundle st bs) ≤ sys.attackerWealth st by
    exact this (sys.withFlashLoan s B) bundle h0
  intro st bs hst
  induction bs generalizing st with
  | nil => exact Int.le_refl _
  | cons a rest ih =>
    have hnext_valid := h_step_valid st a hst
    have hstep := h_step_wealth st a hst
    have hrest := ih (sys.step st a) hnext_valid
    exact Int.le_trans hrest hstep

end SolanaFlashGuard.Core
