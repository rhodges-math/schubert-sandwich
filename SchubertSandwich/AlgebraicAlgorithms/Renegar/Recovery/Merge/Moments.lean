import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Values
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Capacity
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.TensorMoments

/-! # Rows of the physical tensor matrix use the same sparse moments as the chart -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- Summing a tensor query over sample labels gives its full character moment on active rows and
zero on padding. -/
theorem recoveryTensor_matrix_sum {X : Type*} {m : ℕ} (sample : Finset X)
    (signs : X → Fin m → SignType) (L : SignMergePairLayout) (k first : ℕ)
    (left : CompressedSignTable (fun x : sample => recoveryLocalSign (k := 2 ^ k) first (signs x)))
    (right : CompressedSignTable (fun x : sample => recoveryLocalSign (k := 2 ^ k) (first + 2
      ^ k) (signs x)))
    (hl : left.size ≤ L.slots) (hr : right.size ≤ L.slots) (row : Fin (L.slots * L.slots)) :
    let A := signTensorQueryMatrix hl hr (integerTernaryQueryMatrix left.query left.pattern)
      (integerTernaryQueryMatrix right.query right.pattern)
    let label := fun x : sample => signTensorLabel hl hr (left.label x) (right.label x)
    (∑ x, A row (label x)) =
      if recoveryTensorPresent L left.size right.size row.val then
        signMoment sample signs (recoveryExtendPower first (recoveryTensorPowers L left.query
          right.query row.val))
      else 0 := by
  intro A label
  let a := fun x : X => recoveryLocalSign (k := 2 ^ k) first (signs x)
  let b := fun x : X => recoveryLocalSign (k := 2 ^ k) (first + 2 ^ k) (signs x)
  have h := sturmTensorSampleMoments sample a b left right hl hr row
  refine h.trans ?_
  unfold recoveryTensorPresent recoveryTensorPowers
  rw [dite_eq_left row.isLt, dite_eq_left row.isLt]
  let pair := signTensorPair row
  by_cases ha : pair.1.val < left.size ∧ pair.2.val < right.size
  · rw [dite_eq_left ha, decide_eq_true ha, ite_eq_left (rfl : true = true), dite_eq_left ha,
    recoveryExtendPower_moment]
    let e := left.query ⟨pair.1.val, ha.1⟩
    let f := right.query ⟨pair.2.val, ha.2⟩
    unfold signMoment
    apply Finset.sum_congr rfl
    intro x _
    change (∏ i : Fin (2 ^ k) ⊕ Fin (2 ^ k),
        (signedInteger (Sum.elim (a x) (b x) i)) ^ (Sum.elim e f i).val) =
      ∏ i : Fin (2 ^ k + 2 ^ k), (signedInteger (recoveryLocalSign first (signs x) i)) ^
        (ternaryQueryAppend e f i).val
    have hSigns := recoveryLocalSign_append (k := 2 ^ k) (l := 2 ^ k) (signs x) first
    rw [← hSigns]
    let E : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ k + 2 ^ k) := finSumFinEquiv
    have hProduct := E.prod_comp (fun j => (signedInteger ((ternaryQueryAppend (a x) (b x)) j)) ^
      (ternaryQueryAppend e f j).val)
    simpa only [E, ternaryQueryAppend, Function.comp_apply, Equiv.symm_apply_apply] using hProduct
  · rw [dite_eq_right ha, decide_eq_false ha]
    exact (ite_eq_right (by decide : ¬ false = true)).symm

end RelativizedClasses
