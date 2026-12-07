import SchubertSandwich.Permanents.ValiantClauseSystem
import SchubertSandwich.Permanents.ValiantOccurrenceRanks
import SchubertSandwich.Permanents.ValiantCyclePermanent
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-! # Variable and clause cycle components

Each fibre has a dummy vertex followed by its occurrences in increasing rank. Variable
loops and successor edges encode false and true assignments. Clause loops have weight one;
the dummy successor edge has weight minus one and a selected literal cuts its successor edge.
-/

noncomputable section

namespace Permanents.ClauseSystem

variable {V C M : ℕ}

/-- Variable loop weights before selecting the literal ports. -/
def variableBaseLoopWeight (system : ClauseSystem V C M) (v : Fin V) :
    Fin (fibreCount system.var v + 1) → ℤ :=
  Fin.cases 1 (fun rank =>
    if system.sign ((fibreRankEquiv system.var v).symm rank).val then 0 else 1)

/-- Variable successor weights before selecting the literal ports. -/
def variableBaseCycleWeight (system : ClauseSystem V C M) (v : Fin V) :
    Fin (fibreCount system.var v + 1) → ℤ :=
  Fin.cases 1 (fun rank =>
    if system.sign ((fibreRankEquiv system.var v).symm rank).val then 1 else 0)

/-- Selecting ports keeps a variable loop exactly when the occurrence permits false. -/
def variableSelectedLoopWeight (system : ClauseSystem V C M) (choice : Fin M → Fin 2)
    (v : Fin V) : Fin (fibreCount system.var v + 1) → ℤ :=
  Fin.cases 1 (fun rank =>
    let j := ((fibreRankEquiv system.var v).symm rank).val
    if choice j = truthPort (system.sign j) false then 1 else 0)

/-- Selecting ports keeps a variable successor edge exactly when the occurrence permits true. -/
def variableSelectedCycleWeight (system : ClauseSystem V C M) (choice : Fin M → Fin 2)
    (v : Fin V) : Fin (fibreCount system.var v + 1) → ℤ :=
  Fin.cases 1 (fun rank =>
    let j := ((fibreRankEquiv system.var v).symm rank).val
    if choice j = truthPort (system.sign j) true then 1 else 0)

/-- The unselected variable component has its dummy at zero and occurrences at rank plus one. -/
def variableBaseMatrix (system : ClauseSystem V C M) (v : Fin V) :
    Matrix (Fin (fibreCount system.var v + 1)) (Fin (fibreCount system.var v + 1)) ℤ :=
  loopCycleMatrix (finRotate _) (system.variableBaseLoopWeight v) (system.variableBaseCycleWeight v)

/-- The variable component after the occurrence ports have been selected. -/
def variableSelectedMatrix (system : ClauseSystem V C M) (choice : Fin M → Fin 2) (v : Fin V) :
    Matrix (Fin (fibreCount system.var v + 1)) (Fin (fibreCount system.var v + 1)) ℤ :=
  loopCycleMatrix (finRotate _) (system.variableSelectedLoopWeight choice v)
    (system.variableSelectedCycleWeight choice v)

/-- The dummy clause successor has weight minus one; occurrence successors have weight one. -/
def clauseBaseCycleWeight (system : ClauseSystem V C M) (c : Fin C) :
    Fin (fibreCount system.clause c + 1) → ℤ := Fin.cases (-1) (fun _ => 1)

/-- A selected true literal cuts its clause successor edge; the dummy keeps weight minus one. -/
def clauseSelectedCycleWeight (system : ClauseSystem V C M) (choice : Fin M → Fin 2)
    (c : Fin C) : Fin (fibreCount system.clause c + 1) → ℤ :=
  Fin.cases (-1) (fun rank =>
    if choice ((fibreRankEquiv system.clause c).symm rank).val = 1 then 0 else 1)

/-- The clause component includes a cancelling dummy vertex even when the clause is empty. -/
def clauseBaseMatrix (system : ClauseSystem V C M) (c : Fin C) :
    Matrix (Fin (fibreCount system.clause c + 1)) (Fin (fibreCount system.clause c + 1)) ℤ :=
  loopCycleMatrix (finRotate _) (fun _ => 1) (system.clauseBaseCycleWeight c)

/-- The clause component after true literal occurrences have cut their successor edges. -/
def clauseSelectedMatrix (system : ClauseSystem V C M) (choice : Fin M → Fin 2) (c : Fin C) :
    Matrix (Fin (fibreCount system.clause c + 1)) (Fin (fibreCount system.clause c + 1)) ℤ :=
  loopCycleMatrix (finRotate _) (fun _ => 1) (system.clauseSelectedCycleWeight choice c)

end Permanents.ClauseSystem
