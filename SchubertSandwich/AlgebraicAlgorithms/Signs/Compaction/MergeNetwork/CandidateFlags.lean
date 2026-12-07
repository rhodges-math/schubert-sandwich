import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.TensorReadout

/-! # Padding rows never survive either stable selection -/

namespace RelativizedClasses

open PolynomialSystems Matrix

/-- Every retained pattern or query has both child coordinates in their active prefixes. -/
theorem signTensorCompression_candidate_active {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]
    {l : X → I → SignType} {r : X → J → SignType} (L : CompressedSignTable l)
      (R : CompressedSignTable r)
    {left right q bound : ℕ} (hl : L.size ≤ left) (hr : R.size ≤ right)
    (h : left * right + 1 ≤ 2 ^ q) (hsize : Fintype.card X ≤ 2 ^ bound)
    (hbits : (left * right + bound) * (left * right) + 1 < 2 ^ q)
    (hGram : (left * right + (left * right + 2 * 0) + 1) * (left * right) + 1 < 2 ^ q)
    (b : Fin (left * right) → ℤ) :
    let A := signTensorQueryMatrix hl hr (integerTernaryQueryMatrix L.query L.pattern)
      (integerTernaryQueryMatrix R.query R.pattern)
    let label := fun x => signTensorLabel hl hr (L.label x) (R.label x)
    let hm := (Nat.le_succ (left * right)).trans h
    let src := signCramerInputs (integerMatrixWord hm A) (paddedSignMoments b)
    let active (i : Fin (2 ^ q)) := ∃ hi : i.val < left * right,
      (signTensorPair (⟨i.val, hi⟩ : Fin (left * right))).1.val < L.size ∧
        (signTensorPair (⟨i.val, hi⟩ : Fin (left * right))).2.val < R.size
    (∀ row, b row = ∑ x, A row (label x)) →
      (∀ i, (signCramerFlags q (left * right)).circuit.eval src i = true → active i) ∧
      (∀ i, (signRowFlags q (left * right)).circuit.eval src i = true → active i) := by
  classical
  intro A label hm src active hMom
  let keep := tensorOccupiedColumns label
  let columns := (signCramerFlags q (left * right)).circuit.eval src
  have hColumns : columns = paddedIndexFlags keep := by
    funext i
    exact signTensorCramerFlags_fromTables L R hl hr h hsize hbits b i hMom
  constructor
  · intro i hi
    change columns i = true at hi
    rw [hColumns, paddedIndexFlags] at hi
    by_cases hj : i.val < left * right
    · rw [dite_eq_left hj] at hi
      obtain ⟨x, hx⟩ := (tensorOccupiedColumns_iff label _).mp hi
      exact ⟨hj, hx ▸ signTensorLabel_active hl hr (L.label x) (R.label x)⟩
    · rw [dite_eq_right hj] at hi
      contradiction
  · intro i hi
    have hKeep (j : Fin (left * right)) : keep j = true ↔ columns (j.castLE hm) = true := by
      rw [hColumns, paddedIndexFlags_castLE]
    let c := stableIndicesEquiv keep
    let c' := c.trans (Equiv.subtypeEquivRight hKeep)
    let A' := signTensorQueryMatrix hl hr (ternaryQueryMatrix L.query L.pattern)
      (ternaryQueryMatrix R.query R.pattern)
    have hA' : A.map (Int.castRingHom ℚ) = A' := by
      change (signTensorQueryMatrix hl hr _ _).map (Int.castRingHom ℚ) = A'
      rw [map_signTensorQueryMatrix, map_integerTernaryQueryMatrix, map_integerTernaryQueryMatrix]
    have hB' : (A.map (Int.castRingHom ℚ)).submatrix id (Subtype.val ∘ c') =
        A'.submatrix id (Subtype.val ∘ c) := by
      rw [hA']
      rfl
    have hAbs : ∀ j k, (A j k).natAbs ≤ 2 ^ (0 : ℕ) :=
      signTensorQueryMatrix_natAbs_le hl hr _ _ (integerTernaryQueryMatrix_natAbs_le L.query
        L.pattern)
        (integerTernaryQueryMatrix_natAbs_le R.query R.pattern)
    have he := signRowFlags_occupied h A b hAbs hGram i c'
    change (signRowFlags q (left * right)).circuit.eval src i = _ at he
    rw [he] at hi
    by_cases hj : i.val < left * right
    · rw [dite_eq_left hj, decide_eq_true_eq, hB'] at hi
      exact ⟨hj, stableTensorRetainedRow_active L R hl hr keep
        (tensorOccupiedColumns_iff label) c ⟨i.val, hj⟩ hi⟩
    · rw [dite_eq_right hj] at hi
      contradiction

end RelativizedClasses
