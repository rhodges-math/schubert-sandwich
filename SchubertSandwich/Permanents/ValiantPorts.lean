import SchubertSandwich.Permanents.ValiantVertexPositions
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-!
# Marked edges of variable and clause gadgets

Port zero marks the variable edge used when the literal is false. Port one marks the extra
loop at the clause occurrence; the XOR attachment selects exactly one of these two edges.
-/

namespace Permanents

/-- The variable-cycle vertex belonging to a literal occurrence. -/
def variableOccurrence {V C M : ℕ} (system : ClauseSystem V C M) (j : Fin M) :
    ClauseVertices system :=
  .inl ⟨system.var j, (fibreRankEquiv system.var (system.var j) ⟨j, rfl⟩).succ⟩

/-- The clause-cycle vertex belonging to a literal occurrence. -/
def clauseOccurrence {V C M : ℕ} (system : ClauseSystem V C M) (j : Fin M) :
    ClauseVertices system :=
  .inr ⟨system.clause j, (fibreRankEquiv system.clause (system.clause j) ⟨j, rfl⟩).succ⟩

/-- The source vertex of either marked edge of one literal occurrence. -/
def clausePortSource {V C M : ℕ} (system : ClauseSystem V C M) (pair : Fin M × Fin 2) :
    ClauseVertices system :=
  if pair.2 = 0 then variableOccurrence system pair.1 else clauseOccurrence system pair.1

/-- The marked variable edge is a loop for a positive literal and a cycle edge for a negative
one. -/
def clausePortTarget {V C M : ℕ} (system : ClauseSystem V C M) (pair : Fin M × Fin 2) :
    ClauseVertices system :=
  if pair.2 = 0 then
    if system.sign pair.1 then variableOccurrence system pair.1 else
      .inl ⟨system.var pair.1,
        finRotate (fibreCount system.var (system.var pair.1) + 1)
          (fibreRankEquiv system.var (system.var pair.1) ⟨pair.1, rfl⟩).succ⟩
  else clauseOccurrence system pair.1

/-- The variable and clause copies of occurrence indices occupy consecutive flat blocks. -/
theorem clausePortSource_val {V C M : ℕ} (system : ClauseSystem V C M)
    (j : Fin M) (port : Fin 2) :
    (clauseVertexEquiv system (clausePortSource system (j, port))).val =
      V + C + M * port.val + j.val := by
  fin_cases port
  · change (clauseVertexEquiv system (variableOccurrence system j)).val =
      V + C + M * 0 + j.val
    rw [Nat.mul_zero, Nat.add_zero]
    exact clauseVertexEquiv_variable_occurrence system j
  · change (clauseVertexEquiv system (clauseOccurrence system j)).val =
      V + C + M * 1 + j.val
    exact (clauseVertexEquiv_clause_occurrence system j).trans (by omega)

/-- Different marked ports have different source vertices, including the two copies of one
literal. -/
theorem clausePortSource_injective {V C M : ℕ} (system : ClauseSystem V C M) :
    Function.Injective (clausePortSource system) := by
  rintro ⟨j, port⟩ ⟨k, otherPort⟩ heq
  have hval := congrArg (fun vertex => (clauseVertexEquiv system vertex).val) heq
  rw [clausePortSource_val, clausePortSource_val] at hval
  have hj := j.isLt
  have hk := k.isLt
  fin_cases port <;> fin_cases otherPort
  · change V + C + M * 0 + j.val = V + C + M * 0 + k.val at hval
    have hjk : j = k := Fin.ext (by omega)
    subst k
    rfl
  · change V + C + M * 0 + j.val = V + C + M * 1 + k.val at hval
    omega
  · change V + C + M * 1 + j.val = V + C + M * 0 + k.val at hval
    omega
  · change V + C + M * 1 + j.val = V + C + M * 1 + k.val at hval
    have hjk : j = k := Fin.ext (by omega)
    subst k
    rfl

end Permanents
