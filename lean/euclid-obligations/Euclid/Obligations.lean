import SolanaFlashGuard

/-!
# Euclid Obligations — the theorem catalog as Lean property schemas

Every entry in the Euclid catalog is a *property schema*: a `Prop` parameterised by
pieces of the protocol model under audit (types, a step function, a pricing function, …).

For each schema `P` this file provides:

* `P`              — the safety property. Proving `P args` is a **PROVED** verdict.
* `P.Refuted`      — a constructive counterexample form. Proving `P.Refuted args`
                     is a **DISPROVED** verdict (an exploit witness).
* `P.not_of_refuted` — a kernel-checked lemma that `P.Refuted args → ¬ P args`, so a
                     DISPROVED verdict really is the negation of the safety property.

The statements live here, not in the agent's files: an agent can only choose *which
model constants* to plug in, never reword the property.
-/

namespace Euclid.Obligations

open SolanaFlashGuard.Core

/-! ## Bundle-level properties

FL-01 and FL-03 need `instance : AtomicSystem State Action` (attacker amounts unconstrained).
FL-02 needs `instance : FlashLoanSystem State Action` (attacker wallet, debt and budget
modelled). -/

/-- **FL-01** No same-slot bundle, of any length and with any amounts, lowers protocol
    equity. -/
def EquitySafe (State Action : Type) [AtomicSystem State Action] : Prop :=
  EquityNonDecreasing State Action

def EquitySafe.Refuted (State Action : Type) [sys : AtomicSystem State Action] : Prop :=
  ∃ (s : State) (slot : Slot) (bundle : List Action),
    sys.valid s ∧ allSameSlot sys.actionSlot slot bundle ∧
    sys.protocolEquity (execBundle s bundle) < sys.protocolEquity s

theorem EquitySafe.not_of_refuted {State Action : Type} [sys : AtomicSystem State Action]
    (h : EquitySafe.Refuted State Action) : ¬ EquitySafe State Action := by
  intro hsafe
  obtain ⟨s, slot, bundle, hv, hs, hlt⟩ := h
  have := hsafe s slot bundle hv hs
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt this)

/-- **FL-02** No same-slot bundle, with any flash-loan budget, raises attacker net wealth. -/
def NoExtraction (State Action : Type) [FlashLoanSystem State Action] : Prop :=
  NoAtomicExtraction State Action

def NoExtraction.Refuted (State Action : Type) [sys : FlashLoanSystem State Action] : Prop :=
  ∃ (s : State) (B : Nat) (slot : Slot) (bundle : List Action),
    sys.valid s ∧ allSameSlot sys.actionSlot slot bundle ∧
    sys.attackerWealth (execBundle (sys.withFlashLoan s B) bundle) >
      sys.attackerWealth (sys.withFlashLoan s B)

theorem NoExtraction.not_of_refuted {State Action : Type} [sys : FlashLoanSystem State Action]
    (h : NoExtraction.Refuted State Action) : ¬ NoExtraction State Action := by
  intro hsafe
  obtain ⟨s, B, slot, bundle, hv, hs, hgt⟩ := h
  have := hsafe s B slot bundle hv hs
  exact Int.lt_irrefl _ (Int.lt_of_lt_of_le hgt this)

/-- A `FlashLoanExploit` witness from the core library refutes `NoExtraction`. -/
theorem NoExtraction.refuted_of_exploit {State Action : Type} [FlashLoanSystem State Action]
    (e : FlashLoanExploit State Action) : NoExtraction.Refuted State Action :=
  ⟨e.initState, e.flashBudget, e.slot, e.bundle, e.h_valid, e.h_same_slot, e.h_profitable⟩

/-- **FL-03** No same-slot bundle, of any length and with any amounts, lowers signed protocol
    equity (`Int`), avoiding `Nat` saturating-subtraction masking from zero-surplus states. -/
def SolvencySafe (State Action : Type) [sys : AtomicSystem State Action]
    (equity : State → Int) : Prop :=
  ∀ (s : State) (slot : Slot) (bundle : List Action),
    sys.valid s → allSameSlot sys.actionSlot slot bundle →
    equity (execBundle s bundle) ≥ equity s

def SolvencySafe.Refuted (State Action : Type) [sys : AtomicSystem State Action]
    (equity : State → Int) : Prop :=
  ∃ (s : State) (slot : Slot) (bundle : List Action),
    sys.valid s ∧ allSameSlot sys.actionSlot slot bundle ∧
    equity (execBundle s bundle) < equity s

theorem SolvencySafe.not_of_refuted {State Action : Type} [AtomicSystem State Action]
    {equity : State → Int} (h : SolvencySafe.Refuted State Action equity) :
    ¬ SolvencySafe State Action equity := by
  intro hsafe
  obtain ⟨s, slot, bundle, hv, hs, hlt⟩ := h
  have := hsafe s slot bundle hv hs
  exact Int.lt_irrefl _ (Int.lt_of_lt_of_le hlt this)

/-! ## Sanity obligations — these guard against vacuous models

A safety proof says nothing if the model cannot express the loss. These four are
checked alongside FL-01 / FL-02 / FL-03 and reported next to them. -/

/-- **SAN-01** At least one state satisfies `valid` (otherwise every `∀ valid s` is empty). -/
def ValidInhabited (State Action : Type) [sys : AtomicSystem State Action] : Prop :=
  ∃ s : State, sys.valid s

def ValidInhabited.Refuted (State Action : Type) [sys : AtomicSystem State Action] : Prop :=
  ∀ s : State, ¬ sys.valid s

theorem ValidInhabited.not_of_refuted {State Action : Type} [AtomicSystem State Action]
    (h : ValidInhabited.Refuted State Action) : ¬ ValidInhabited State Action :=
  fun ⟨s, hs⟩ => h s hs

/-- **SAN-02** In some valid state, some action changes attacker wealth. If none does, the
    model cannot express extraction and FL-02 is trivially true. -/
def WealthResponsive (State Action : Type) [sys : FlashLoanSystem State Action] : Prop :=
  ∃ (s : State) (a : Action), sys.valid s ∧ sys.attackerWealth (sys.step s a) ≠ sys.attackerWealth s

def WealthResponsive.Refuted (State Action : Type) [sys : FlashLoanSystem State Action] : Prop :=
  ∀ (s : State) (a : Action), sys.valid s → sys.attackerWealth (sys.step s a) = sys.attackerWealth s

theorem WealthResponsive.not_of_refuted {State Action : Type} [FlashLoanSystem State Action]
    (h : WealthResponsive.Refuted State Action) : ¬ WealthResponsive State Action :=
  fun ⟨s, a, hv, hne⟩ => hne (h s a hv)

/-- **SAN-03** In some valid state, some action changes protocol equity. If none does, the
    model cannot express a loss and FL-01 is trivially true. -/
def EquityResponsive (State Action : Type) [sys : AtomicSystem State Action] : Prop :=
  ∃ (s : State) (a : Action), sys.valid s ∧ sys.protocolEquity (sys.step s a) ≠ sys.protocolEquity s

def EquityResponsive.Refuted (State Action : Type) [sys : AtomicSystem State Action] : Prop :=
  ∀ (s : State) (a : Action), sys.valid s → sys.protocolEquity (sys.step s a) = sys.protocolEquity s

theorem EquityResponsive.not_of_refuted {State Action : Type} [AtomicSystem State Action]
    (h : EquityResponsive.Refuted State Action) : ¬ EquityResponsive State Action :=
  fun ⟨s, a, hv, hne⟩ => hne (h s a hv)

/-- **SAN-04** `withFlashLoan` is net-wealth-neutral on every valid state (crediting wallet and
    debt equally) and non-trivial for some valid state and positive budget `B > 0`. -/
def FlashLoanWellFormed (State Action : Type) [sys : FlashLoanSystem State Action] : Prop :=
  (∀ (s : State) (B : Nat), sys.valid s →
    sys.attackerWealth (sys.withFlashLoan s B) = sys.attackerWealth s) ∧
  (∃ (s : State) (B : Nat), sys.valid s ∧ B > 0 ∧ sys.withFlashLoan s B ≠ s)

def FlashLoanWellFormed.Refuted (State Action : Type) [sys : FlashLoanSystem State Action] : Prop :=
  (∃ (s : State) (B : Nat), sys.valid s ∧
    sys.attackerWealth (sys.withFlashLoan s B) ≠ sys.attackerWealth s) ∨
  (∀ (s : State) (B : Nat), sys.valid s → B > 0 → sys.withFlashLoan s B = s)

theorem FlashLoanWellFormed.not_of_refuted {State Action : Type} [FlashLoanSystem State Action]
    (h : FlashLoanWellFormed.Refuted State Action) : ¬ FlashLoanWellFormed State Action := by
  intro ⟨hneutral, s, B, hv, hpos, hne⟩
  cases h with
  | inl hbad =>
    obtain ⟨s', B', hv', hne'⟩ := hbad
    exact hne' (hneutral s' B' hv')
  | inr htriv =>
    exact hne (htriv s B hv hpos)

/-! ## Instruction-boundary invariants -/

/-- **INV-01** A named invariant survives every single instruction (so it holds at every
    instruction boundary of every transaction, including mid-CPI). -/
def InvariantPreserved {S A : Type} (inv : S → Prop) (step : S → A → S) : Prop :=
  ∀ (s : S) (a : A), inv s → inv (step s a)

def InvariantPreserved.Refuted {S A : Type} (inv : S → Prop) (step : S → A → S) : Prop :=
  ∃ (s : S) (a : A), inv s ∧ ¬ inv (step s a)

theorem InvariantPreserved.not_of_refuted {S A : Type} {inv : S → Prop} {step : S → A → S}
    (h : InvariantPreserved.Refuted inv step) : ¬ InvariantPreserved inv step :=
  fun hp => let ⟨s, a, hi, hn⟩ := h; hn (hp s a hi)

/-- Lifting lemma: a per-step invariant holds after any instruction sequence. -/
theorem InvariantPreserved.bundle {S A : Type} {inv : S → Prop} {step : S → A → S}
    (h : InvariantPreserved inv step) (s : S) (bundle : List A) (hs : inv s) :
    inv (bundle.foldl step s) := by
  induction bundle generalizing s with
  | nil => exact hs
  | cons a rest ih => exact ih (step s a) (h s a hs)

/-! ## Rounding, fees and round trips -/

/-- **RT-01** A value-in → value-out round trip never returns more than was put in. -/
def RoundTripNoProfit {S : Type} (valid : S → Prop) (roundTrip : S → Nat → Nat) : Prop :=
  ∀ (s : S) (x : Nat), valid s → roundTrip s x ≤ x

def RoundTripNoProfit.Refuted {S : Type} (valid : S → Prop) (roundTrip : S → Nat → Nat) : Prop :=
  ∃ (s : S) (x : Nat), valid s ∧ roundTrip s x > x

theorem RoundTripNoProfit.not_of_refuted {S : Type} {valid : S → Prop} {roundTrip : S → Nat → Nat}
    (h : RoundTripNoProfit.Refuted valid roundTrip) : ¬ RoundTripNoProfit valid roundTrip :=
  fun hp => let ⟨s, x, hv, hgt⟩ := h; Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (hp s x hv))

/-- `n`-fold iteration of a round trip (an atomic loop of `n` round trips). -/
def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iterate f n (f x)

/-- Lifting lemma: a no-profit round trip stays no-profit when looped any number of times. -/
theorem RoundTripNoProfit.loop {S : Type} {valid : S → Prop} {roundTrip : S → Nat → Nat}
    (h : RoundTripNoProfit valid roundTrip) (s : S) (hv : valid s) (n x : Nat) :
    iterate (roundTrip s) n x ≤ x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl x
  | succ k ih => exact Nat.le_trans (ih (roundTrip s x)) (h s x hv)

/-- **RT-02** A stateful two-leg round trip (`legIn` mutating state `s` to `s'` and returning
    intermediate amount `mid`, followed by `legOut` on `s'`) never returns more than `x`. -/
def StatefulRoundTripNoProfit {S : Type} (valid : S → Prop)
    (legIn : S → Nat → S × Nat) (legOut : S → Nat → Nat) : Prop :=
  ∀ (s : S) (x : Nat), valid s →
    let (s', mid) := legIn s x
    legOut s' mid ≤ x

def StatefulRoundTripNoProfit.Refuted {S : Type} (valid : S → Prop)
    (legIn : S → Nat → S × Nat) (legOut : S → Nat → Nat) : Prop :=
  ∃ (s : S) (x : Nat), valid s ∧
    let (s', mid) := legIn s x
    legOut s' mid > x

theorem StatefulRoundTripNoProfit.not_of_refuted {S : Type} {valid : S → Prop}
    {legIn : S → Nat → S × Nat} {legOut : S → Nat → Nat}
    (h : StatefulRoundTripNoProfit.Refuted valid legIn legOut) :
    ¬ StatefulRoundTripNoProfit valid legIn legOut := by
  intro hp
  obtain ⟨s, x, hv, hgt⟩ := h
  have hle := hp s x hv
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt hle)

/-- **FEE-01** Every nonzero trade pays a nonzero fee (no dust-sized fee bypass). -/
def FeeNeverZero {S : Type} (valid : S → Prop) (fee : S → Nat → Nat) : Prop :=
  ∀ (s : S) (amount : Nat), valid s → amount > 0 → fee s amount ≥ 1

def FeeNeverZero.Refuted {S : Type} (valid : S → Prop) (fee : S → Nat → Nat) : Prop :=
  ∃ (s : S) (amount : Nat), valid s ∧ amount > 0 ∧ fee s amount = 0

theorem FeeNeverZero.not_of_refuted {S : Type} {valid : S → Prop} {fee : S → Nat → Nat}
    (h : FeeNeverZero.Refuted valid fee) : ¬ FeeNeverZero valid fee := by
  intro hp
  obtain ⟨s, a, hv, ha, hz⟩ := h
  have := hp s a hv ha
  omega

/-- **FEE-02** The fee never exceeds the amount it is charged on. -/
def FeeBounded {S : Type} (valid : S → Prop) (fee : S → Nat → Nat) : Prop :=
  ∀ (s : S) (amount : Nat), valid s → fee s amount ≤ amount

def FeeBounded.Refuted {S : Type} (valid : S → Prop) (fee : S → Nat → Nat) : Prop :=
  ∃ (s : S) (amount : Nat), valid s ∧ fee s amount > amount

theorem FeeBounded.not_of_refuted {S : Type} {valid : S → Prop} {fee : S → Nat → Nat}
    (h : FeeBounded.Refuted valid fee) : ¬ FeeBounded valid fee :=
  fun hp => let ⟨s, a, hv, hgt⟩ := h; Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (hp s a hv))

/-! ## Share accounting -/

/-- **SHR-01** A deposit that mints zero shares takes zero assets
    (first-depositor / donation share-inflation theft is impossible). -/
def NoZeroShareMint {S : Type} (valid : S → Prop)
    (minted : S → Nat → Nat) (taken : S → Nat → Nat) : Prop :=
  ∀ (s : S) (assets : Nat), valid s → minted s assets = 0 → taken s assets = 0

def NoZeroShareMint.Refuted {S : Type} (valid : S → Prop)
    (minted : S → Nat → Nat) (taken : S → Nat → Nat) : Prop :=
  ∃ (s : S) (assets : Nat), valid s ∧ minted s assets = 0 ∧ taken s assets > 0

theorem NoZeroShareMint.not_of_refuted {S : Type} {valid : S → Prop}
    {minted taken : S → Nat → Nat}
    (h : NoZeroShareMint.Refuted valid minted taken) : ¬ NoZeroShareMint valid minted taken := by
  intro hp
  obtain ⟨s, a, hv, hm, ht⟩ := h
  have := hp s a hv hm
  omega

/-- **SHR-02** Deposit `stake`, donate `donation` straight to the vault, redeem:
    the attacker never gets back more than `stake + donation`. -/
def DonationNoProfit {S : Type} (valid : S → Prop) (redeemed : S → Nat → Nat → Nat) : Prop :=
  ∀ (s : S) (stake donation : Nat), valid s → redeemed s stake donation ≤ stake + donation

def DonationNoProfit.Refuted {S : Type} (valid : S → Prop)
    (redeemed : S → Nat → Nat → Nat) : Prop :=
  ∃ (s : S) (stake donation : Nat), valid s ∧ redeemed s stake donation > stake + donation

theorem DonationNoProfit.not_of_refuted {S : Type} {valid : S → Prop}
    {redeemed : S → Nat → Nat → Nat}
    (h : DonationNoProfit.Refuted valid redeemed) : ¬ DonationNoProfit valid redeemed :=
  fun hp => let ⟨s, a, d, hv, hgt⟩ := h; Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (hp s a d hv))

/-- **SET-01** A withdrawal of `shares` pays at most its pro-rata slice of *net* equity
    (pending losses are settled before anyone exits), and pays `0` when `totalShares = 0`. -/
def ProRataOfNet {P : Type} (valid : P → Prop) (payout : P → Nat → Nat)
    (netEquity : P → Nat) (totalShares : P → Nat) : Prop :=
  ∀ (p : P) (shares : Nat), valid p → shares ≤ totalShares p →
    payout p shares * totalShares p ≤ shares * netEquity p ∧
    (totalShares p = 0 → payout p shares = 0)

def ProRataOfNet.Refuted {P : Type} (valid : P → Prop) (payout : P → Nat → Nat)
    (netEquity : P → Nat) (totalShares : P → Nat) : Prop :=
  ∃ (p : P) (shares : Nat), valid p ∧ shares ≤ totalShares p ∧
    (payout p shares * totalShares p > shares * netEquity p ∨
      (totalShares p = 0 ∧ payout p shares > 0))

theorem ProRataOfNet.not_of_refuted {P : Type} {valid : P → Prop} {payout : P → Nat → Nat}
    {netEquity totalShares : P → Nat}
    (h : ProRataOfNet.Refuted valid payout netEquity totalShares) :
    ¬ ProRataOfNet valid payout netEquity totalShares := by
  intro hp
  obtain ⟨p, sh, hv, hle, hor⟩ := h
  obtain ⟨hpro, hz⟩ := hp p sh hv hle
  cases hor with
  | inl hgt => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt hpro)
  | inr hzero =>
    have hpz := hz hzero.1
    omega

/-! ## Oracles and externally controlled state -/

/-- **ORC-01** A value the protocol relies on (borrow power, payout, …) stays under a cap
    that does not depend on the attacker-controlled environment `E`
    (AMM reserves, stake-pool balance, …). -/
def EnvBounded {S E : Type} (valid : S → Prop) (value : S → E → Nat) (cap : S → Nat) : Prop :=
  ∀ (s : S) (env : E), valid s → value s env ≤ cap s

def EnvBounded.Refuted {S E : Type} (valid : S → Prop) (value : S → E → Nat)
    (cap : S → Nat) : Prop :=
  ∃ (s : S) (env : E), valid s ∧ value s env > cap s

theorem EnvBounded.not_of_refuted {S E : Type} {valid : S → Prop} {value : S → E → Nat}
    {cap : S → Nat} (h : EnvBounded.Refuted valid value cap) : ¬ EnvBounded valid value cap :=
  fun hp => let ⟨s, e, hv, hgt⟩ := h; Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (hp s e hv))

/-- **ORC-02** The rate used to pay users on the way *in* never exceeds either the live
    or the cached rate. -/
def InflowConservative (rate : Nat → Nat → Nat) : Prop :=
  ∀ (live cached : Nat), rate live cached ≤ live ∧ rate live cached ≤ cached

def InflowConservative.Refuted (rate : Nat → Nat → Nat) : Prop :=
  ∃ (live cached : Nat), rate live cached > live ∨ rate live cached > cached

theorem InflowConservative.not_of_refuted {rate : Nat → Nat → Nat}
    (h : InflowConservative.Refuted rate) : ¬ InflowConservative rate := by
  intro hp
  obtain ⟨l, c, hor⟩ := h
  have := hp l c
  omega

/-- **ORC-03** The rate charged to users on the way *out* is never below either the live
    or the cached rate. -/
def OutflowConservative (rate : Nat → Nat → Nat) : Prop :=
  ∀ (live cached : Nat), live ≤ rate live cached ∧ cached ≤ rate live cached

def OutflowConservative.Refuted (rate : Nat → Nat → Nat) : Prop :=
  ∃ (live cached : Nat), rate live cached < live ∨ rate live cached < cached

theorem OutflowConservative.not_of_refuted {rate : Nat → Nat → Nat}
    (h : OutflowConservative.Refuted rate) : ¬ OutflowConservative rate := by
  intro hp
  obtain ⟨l, c, hor⟩ := h
  have := hp l c
  omega

/-- **ORC-04** A price is only accepted if it was published at or before `now`
    and is at most `maxStale` slots old. -/
def StalenessEnforced {F : Type} (accepts : F → Slot → Prop) (publishSlot : F → Slot)
    (maxStale : Nat) : Prop :=
  ∀ (feed : F) (now : Slot), accepts feed now →
    publishSlot feed ≤ now ∧ now - publishSlot feed ≤ maxStale

def StalenessEnforced.Refuted {F : Type} (accepts : F → Slot → Prop) (publishSlot : F → Slot)
    (maxStale : Nat) : Prop :=
  ∃ (feed : F) (now : Slot), accepts feed now ∧
    (publishSlot feed > now ∨ now - publishSlot feed > maxStale)

theorem StalenessEnforced.not_of_refuted {F : Type} {accepts : F → Slot → Prop}
    {publishSlot : F → Slot} {maxStale : Nat}
    (h : StalenessEnforced.Refuted accepts publishSlot maxStale) :
    ¬ StalenessEnforced accepts publishSlot maxStale := by
  intro hp
  obtain ⟨f, now, hacc, hor⟩ := h
  obtain ⟨h1, h2⟩ := hp f now hacc
  cases hor with
  | inl hgt => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt h1)
  | inr hgt => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt h2)

/-- **ORC-05** In every valid state, partial inflow/outflow rate functions (returning `Option Nat`,
    where `none` models a revert) are conservative whenever they return `some r`: inflow never
    exceeds `live` or `cached`, and outflow is never below `live` or `cached`. -/
def StatefulRateConservative {S : Type} (valid : S → Prop)
    (inflowRate outflowRate : S → Nat → Nat → Option Nat) : Prop :=
  ∀ (s : S) (live cached : Nat), valid s →
    (∀ r, inflowRate s live cached = some r → r ≤ live ∧ r ≤ cached) ∧
    (∀ r, outflowRate s live cached = some r → live ≤ r ∧ cached ≤ r)

def StatefulRateConservative.Refuted {S : Type} (valid : S → Prop)
    (inflowRate outflowRate : S → Nat → Nat → Option Nat) : Prop :=
  ∃ (s : S) (live cached r : Nat), valid s ∧
    ((inflowRate s live cached = some r ∧ (r > live ∨ r > cached)) ∨
      (outflowRate s live cached = some r ∧ (r < live ∨ r < cached)))

theorem StatefulRateConservative.not_of_refuted {S : Type} {valid : S → Prop}
    {inflowRate outflowRate : S → Nat → Nat → Option Nat}
    (h : StatefulRateConservative.Refuted valid inflowRate outflowRate) :
    ¬ StatefulRateConservative valid inflowRate outflowRate := by
  intro hp
  obtain ⟨s, live, cached, r, hv, hor⟩ := h
  obtain ⟨hin, hout⟩ := hp s live cached hv
  cases hor with
  | inl hbad =>
    have := hin r hbad.1
    omega
  | inr hbad =>
    have := hout r hbad.1
    omega

/-- **ORC-06** A price is only accepted if it was published at or before `now`
    and is at most `maxStale feed` slots old (per-feed / configurable staleness bound). -/
def ConfigStalenessEnforced {F : Type} (accepts : F → Slot → Prop)
    (publishSlot : F → Slot) (maxStale : F → Nat) : Prop :=
  ∀ (feed : F) (now : Slot), accepts feed now →
    publishSlot feed ≤ now ∧ now - publishSlot feed ≤ maxStale feed

def ConfigStalenessEnforced.Refuted {F : Type} (accepts : F → Slot → Prop)
    (publishSlot : F → Slot) (maxStale : F → Nat) : Prop :=
  ∃ (feed : F) (now : Slot), accepts feed now ∧
    (publishSlot feed > now ∨ now - publishSlot feed > maxStale feed)

theorem ConfigStalenessEnforced.not_of_refuted {F : Type} {accepts : F → Slot → Prop}
    {publishSlot : F → Slot} {maxStale : F → Nat}
    (h : ConfigStalenessEnforced.Refuted accepts publishSlot maxStale) :
    ¬ ConfigStalenessEnforced accepts publishSlot maxStale := by
  intro hp
  obtain ⟨f, now, hacc, hor⟩ := h
  obtain ⟨h1, h2⟩ := hp f now hacc
  cases hor with
  | inl hgt => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt h1)
  | inr hgt => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt h2)

/-! ## Slot gating and multi-hop routes -/

/-- **SLT-01** A reward claim / vote / exit is only allowed strictly after the slot the
    position was entered in (no same-slot flash-stake sniping). -/
def SlotGated {S : Type} (canAct : S → Slot → Prop) (entrySlot : S → Slot) : Prop :=
  ∀ (s : S) (now : Slot), canAct s now → entrySlot s < now

def SlotGated.Refuted {S : Type} (canAct : S → Slot → Prop) (entrySlot : S → Slot) : Prop :=
  ∃ (s : S) (now : Slot), canAct s now ∧ now ≤ entrySlot s

theorem SlotGated.not_of_refuted {S : Type} {canAct : S → Slot → Prop} {entrySlot : S → Slot}
    (h : SlotGated.Refuted canAct entrySlot) : ¬ SlotGated canAct entrySlot := by
  intro hp
  obtain ⟨s, now, hc, hle⟩ := h
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hp s now hc) hle)

/-- **CYC-01** Any swap route that starts and ends in the same asset returns at most
    what went in, for every route length. -/
def NoProfitableCycle {Asset : Type} (route : Asset → List Asset → Nat → Nat) : Prop :=
  ∀ (start : Asset) (mid : List Asset) (amount : Nat),
    route start (mid ++ [start]) amount ≤ amount

def NoProfitableCycle.Refuted {Asset : Type} (route : Asset → List Asset → Nat → Nat) : Prop :=
  ∃ (start : Asset) (mid : List Asset) (amount : Nat),
    route start (mid ++ [start]) amount > amount

theorem NoProfitableCycle.not_of_refuted {Asset : Type} {route : Asset → List Asset → Nat → Nat}
    (h : NoProfitableCycle.Refuted route) : ¬ NoProfitableCycle route :=
  fun hp => let ⟨st, mid, amt, hgt⟩ := h; Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (hp st mid amt))

/-- **CYC-02** In every valid state, any swap route that starts and ends in the same asset
    returns at most what went in, for every route length. -/
def StatefulNoProfitableCycle {S Asset : Type} (valid : S → Prop)
    (route : S → Asset → List Asset → Nat → Nat) : Prop :=
  ∀ (s : S) (start : Asset) (mid : List Asset) (amount : Nat),
    valid s → route s start (mid ++ [start]) amount ≤ amount

def StatefulNoProfitableCycle.Refuted {S Asset : Type} (valid : S → Prop)
    (route : S → Asset → List Asset → Nat → Nat) : Prop :=
  ∃ (s : S) (start : Asset) (mid : List Asset) (amount : Nat),
    valid s ∧ route s start (mid ++ [start]) amount > amount

theorem StatefulNoProfitableCycle.not_of_refuted {S Asset : Type} {valid : S → Prop}
    {route : S → Asset → List Asset → Nat → Nat}
    (h : StatefulNoProfitableCycle.Refuted valid route) :
    ¬ StatefulNoProfitableCycle valid route :=
  fun hp => let ⟨s, st, mid, amt, hv, hgt⟩ := h; Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (hp s st mid amt hv))

/-! ## Solana account, authority, and arithmetic safety -/

/-- **AUTH-01** Every accepted privileged transaction in a valid state is both authorized
    for that state and signed (`isSigner`). -/
def AuthorityEnforced {S Tx : Type} (valid : S → Prop)
    (accepts : S → Tx → Prop) (isAuthorized : S → Tx → Prop) (isSigner : Tx → Prop) : Prop :=
  ∀ (s : S) (tx : Tx), valid s → accepts s tx → isAuthorized s tx ∧ isSigner tx

def AuthorityEnforced.Refuted {S Tx : Type} (valid : S → Prop)
    (accepts : S → Tx → Prop) (isAuthorized : S → Tx → Prop) (isSigner : Tx → Prop) : Prop :=
  ∃ (s : S) (tx : Tx), valid s ∧ accepts s tx ∧ (¬ isAuthorized s tx ∨ ¬ isSigner tx)

theorem AuthorityEnforced.not_of_refuted {S Tx : Type} {valid : S → Prop}
    {accepts isAuthorized : S → Tx → Prop} {isSigner : Tx → Prop}
    (h : AuthorityEnforced.Refuted valid accepts isAuthorized isSigner) :
    ¬ AuthorityEnforced valid accepts isAuthorized isSigner := by
  intro hp
  obtain ⟨s, tx, hv, hacc, hor⟩ := h
  obtain ⟨hauth, hsig⟩ := hp s tx hv hacc
  cases hor with
  | inl hna => exact hna hauth
  | inr hns => exact hns hsig

/-- **ACC-01** Every instruction step from a valid state conserves total lamports across
    the modelled accounts. -/
def LamportConservation {S A : Type} (valid : S → Prop)
    (step : S → A → S) (totalLamports : S → Nat) : Prop :=
  ∀ (s : S) (a : A), valid s → totalLamports (step s a) = totalLamports s

def LamportConservation.Refuted {S A : Type} (valid : S → Prop)
    (step : S → A → S) (totalLamports : S → Nat) : Prop :=
  ∃ (s : S) (a : A), valid s ∧ totalLamports (step s a) ≠ totalLamports s

theorem LamportConservation.not_of_refuted {S A : Type} {valid : S → Prop}
    {step : S → A → S} {totalLamports : S → Nat}
    (h : LamportConservation.Refuted valid step totalLamports) :
    ¬ LamportConservation valid step totalLamports :=
  fun hp => let ⟨s, a, hv, hne⟩ := h; hne (hp s a hv)

/-- **MATH-01** Whenever a checked arithmetic computation succeeds (`some r`) on a valid state,
    its result stays within `bound` (e.g., `u64::MAX` / `u128::MAX` or a domain ceiling). -/
def CheckedArithmeticSafe {S : Type} (valid : S → Prop)
    (compute : S → Nat → Option Nat) (bound : Nat) : Prop :=
  ∀ (s : S) (x r : Nat), valid s → compute s x = some r → r ≤ bound

def CheckedArithmeticSafe.Refuted {S : Type} (valid : S → Prop)
    (compute : S → Nat → Option Nat) (bound : Nat) : Prop :=
  ∃ (s : S) (x r : Nat), valid s ∧ compute s x = some r ∧ r > bound

theorem CheckedArithmeticSafe.not_of_refuted {S : Type} {valid : S → Prop}
    {compute : S → Nat → Option Nat} {bound : Nat}
    (h : CheckedArithmeticSafe.Refuted valid compute bound) :
    ¬ CheckedArithmeticSafe valid compute bound := by
  intro hp
  obtain ⟨s, x, r, hv, hsome, hgt⟩ := h
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (hp s x r hv hsome))

end Euclid.Obligations
