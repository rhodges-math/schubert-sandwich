import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite clause incidences for the Valiant construction

Each literal occurrence records a variable, a clause and a sign. Selecting port one means that
the literal is true; the variable and clause factors express the consistency and satisfaction tests.
-/

noncomputable section

namespace Permanents

open Finset
open scoped Classical

/-- The finite variable, clause and sign data of a list of literal occurrences. -/
structure ClauseSystem (variableCount clauseCount occurrenceCount : ℕ) where
  /-- The variable read by each occurrence. -/
  var : Fin occurrenceCount → Fin variableCount
  /-- The clause containing each occurrence. -/
  clause : Fin occurrenceCount → Fin clauseCount
  /-- Positive literals have sign true and negative literals have sign false. -/
  sign : Fin occurrenceCount → Bool

/-- Port one denotes a true literal, and port zero denotes a false literal. -/
def truthPort (sign value : Bool) : Fin 2 := if value = sign then 1 else 0

/-- A literal selects port one exactly when its variable value agrees with its sign. -/
theorem truthPort_eq_one (sign value : Bool) : truthPort sign value = 1 ↔ value = sign := by
  by_cases h : value = sign <;> simp [truthPort, h]

namespace ClauseSystem

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- The port selection determined by one complete Boolean variable assignment. -/
def ports (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (assignment : Fin variableCount → Bool) : Fin occurrenceCount → Fin 2 :=
  fun occurrence => truthPort (system.sign occurrence) (assignment (system.var occurrence))

/-- Every clause has an occurrence whose variable value agrees with its literal sign. -/
def Satisfies (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (assignment : Fin variableCount → Bool) : Prop :=
  ∀ clause, ∃ occurrence, system.clause occurrence = clause ∧
    assignment (system.var occurrence) = system.sign occurrence

/-- The finite number of satisfying complete variable assignments, including unused variables. -/
def count (system : ClauseSystem variableCount clauseCount occurrenceCount) : ℕ :=
  Fintype.card {assignment : Fin variableCount → Bool // system.Satisfies assignment}

/-- The number of Boolean values consistent with all selected ports of one variable. -/
def variableFactor (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (choice : Fin occurrenceCount → Fin 2) (v : Fin variableCount) : ℤ :=
  ∑ value : Bool, if ∀ occurrence, system.var occurrence = v →
    choice occurrence = truthPort (system.sign occurrence) value then 1 else 0

/-- A clause contributes one exactly when one of its occurrences selects the true-literal port. -/
def clauseFactor (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (choice : Fin occurrenceCount → Fin 2) (clause : Fin clauseCount) : ℤ :=
  if ∃ occurrence, system.clause occurrence = clause ∧ choice occurrence = 1 then 1 else 0

end ClauseSystem

end Permanents
