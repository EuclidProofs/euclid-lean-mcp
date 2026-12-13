import Lean

/-!
# Automated Lean 4 Axiom Auditor

A formal proof is only trustworthy if it contains:
1. **Zero `sorryAx`** (no unfinished proofs), AND
2. **Zero custom unverified `axiom`s** (such as `axiom stake_pool_rate_never_jumps`).

This module uses Lean's kernel axiom collector (`Lean.collectAxioms`) to inspect any
declared theorem and verify that it depends ONLY on Lean's standard foundational
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace SolanaFlashGuard.Core

open Lean

/-- Standard foundational Lean 4 axioms permitted in verified protocol proofs. -/
def standardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Result of auditing a single theorem's transitive axiom footprint. -/
structure AxiomAuditResult where
  theoremName     : Name
  usedAxioms      : List Name
  disallowed      : List Name
  passed          : Bool
  deriving Repr

/-- Inspect a theorem in the current Lean `Environment` and reject `sorryAx` or
    any custom/non-standard axiom. -/
def auditTheorem (env : Environment) (declName : Name) : IO AxiomAuditResult := do
  let coreCtx : Core.Context := {
    fileName := "<axiom-audit>"
    fileMap  := FileMap.ofString ""
  }
  let coreState : Core.State := { env := env }
  let action : CoreM (List Name) := do
    let axs ← Lean.collectAxioms declName
    pure axs.toList
  let (axioms, _) ← action.toIO coreCtx coreState
  let bad := axioms.filter fun ax => !(standardAxioms.contains ax)
  pure {
    theoremName := declName
    usedAxioms  := axioms
    disallowed  := bad
    passed      := bad.isEmpty
  }

end SolanaFlashGuard.Core
