import SchubertSandwich.Permanents.ValiantPorts
import SchubertSandwich.Permanents.ValiantBaseEntries

/-!
# Ordered occurrence searches enumerate the cycle edges

Rotation of the ranked fibre vertices visits the next occurrence and then returns to the dummy.
The flat vertex coordinates therefore agree with the bounded searches used by the matrix writer.
-/

namespace Permanents

/-- Rotating a fibre vertex finds its occurrence rank, or closes the cycle at the dummy. -/
theorem fibreVertexEquiv_rotate {m n : ℕ} (label : Fin m → Fin n) (v : Fin n)
    (index : Fin (fibreCount label v + 1)) :
    fibreVertexEquiv label ⟨v, finRotate _ index⟩ =
      if h : index.val < fibreCount label v then
        .inr ((fibreRankEquiv label v).symm ⟨index.val, h⟩).val else .inl v := by
  by_cases h : index.val < fibreCount label v
  · rw [dite_eq_left h]
    have hr : finRotate (fibreCount label v + 1) index =
        (⟨index.val, h⟩ : Fin (fibreCount label v)).succ := finRotate_of_lt h
    rw [hr]
    exact fibreVertexEquiv_succ label v _
  · rw [dite_eq_right h]
    have hlast : index = Fin.last (fibreCount label v) :=
      Fin.ext (by change index.val = fibreCount label v; have := index.isLt; omega)
    rw [hlast, finRotate_last]
    exact fibreVertexEquiv_zero label v

/-- Variable-cycle rotation has the occurrence block offset, with the variable dummy as sentinel. -/
theorem clauseVertexEquiv_variable_rotate {V C M : ℕ} (system : ClauseSystem V C M)
    (v : Fin V) (index : Fin (fibreCount system.var v + 1)) :
    (clauseVertexEquiv system (.inl ⟨v, finRotate _ index⟩)).val =
      if index.val < fibreCount system.var v then
        V + C + fibreOccurrenceAt system.var v index.val else v.val := by
  unfold clauseVertexEquiv
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
  rw [fibreVertexEquiv_rotate]
  split_ifs with h
  · simp [fibreOccurrenceAt, h]
  · simp

/-- Clause-cycle rotation has the clause occurrence offset, with its dummy as sentinel. -/
theorem clauseVertexEquiv_clause_rotate {V C M : ℕ} (system : ClauseSystem V C M)
    (c : Fin C) (index : Fin (fibreCount system.clause c + 1)) :
    (clauseVertexEquiv system (.inr ⟨c, finRotate _ index⟩)).val =
      if index.val < fibreCount system.clause c then
        V + C + M + fibreOccurrenceAt system.clause c index.val else V + c.val := by
  unfold clauseVertexEquiv
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
  rw [fibreVertexEquiv_rotate]
  split_ifs with h
  · simp [fibreOccurrenceAt, h, Nat.add_assoc]
    omega
  · simp

end Permanents
