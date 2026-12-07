import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignTensor.Cramer

/-! # Candidate tensor matrix rows agree with their sample moments -/

namespace RelativizedClasses

open PolynomialSystems

/-- The moment of a tensor row is the character sum of the associated pair of ternary exponents. -/
theorem sturmTensorSampleMoments {X I J : Type*} [Fintype I] [Fintype J]
    (sample : Finset X) (l : X → I → SignType) (r : X → J → SignType)
    (L : CompressedSignTable (fun x : sample => l x)) (R : CompressedSignTable (fun x : sample =>
      r x))
    {left right : ℕ} (hl : L.size ≤ left) (hr : R.size ≤ right) (row : Fin (left * right)) :
    let pair := signTensorPair row
    let A := signTensorQueryMatrix hl hr (integerTernaryQueryMatrix L.query L.pattern)
      (integerTernaryQueryMatrix R.query R.pattern)
    let label := fun x : sample => signTensorLabel hl hr (L.label x) (R.label x)
    (∑ x, A row (label x)) =
      if h : pair.1.val < L.size ∧ pair.2.val < R.size then
        signMoment sample (fun x => Sum.elim (l x) (r x))
          (Sum.elim (L.query ⟨pair.1.val, h.1⟩) (R.query ⟨pair.2.val, h.2⟩))
      else 0 := by
  intro pair A label
  have he := signTensorMoments hl hr (integerTernaryQueryMatrix L.query L.pattern)
    (integerTernaryQueryMatrix R.query R.pattern) L.label R.label row
  refine he.trans ?_
  by_cases h : pair.1.val < L.size ∧ pair.2.val < R.size
  · change (if h : pair.1.val < L.size ∧ pair.2.val < R.size then _ else 0) = _
    rw [dite_eq_left h, dite_eq_left h, signMoment]
    conv_rhs => rw [← Finset.sum_coe_sort sample]
    apply Finset.sum_congr rfl
    intro x _
    simp only [integerTernaryQueryMatrix, Matrix.of_apply, L.label_spec, R.label_spec,
      Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    rfl
  · change (if h : pair.1.val < L.size ∧ pair.2.val < R.size then _ else 0) = _
    rw [dite_eq_right h, dite_eq_right h]

end RelativizedClasses
