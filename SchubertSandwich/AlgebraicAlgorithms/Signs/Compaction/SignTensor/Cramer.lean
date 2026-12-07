import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.MomentCompression
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignTensor.Matrix
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.CompressedSignTable

/-! # Occupied tensor columns from the fixed moment bank -/

namespace RelativizedClasses

open PolynomialSystems Matrix

private theorem identityPad_natAbs_le {m slots : ℕ} (h : m ≤ slots)
    (A : Matrix (Fin m) (Fin m) ℤ) (hA : ∀ i j, (A i j).natAbs ≤ 1) (i j : Fin slots) :
    (PolynomialSystems.MatrixPadding.identityPad h A i j).natAbs ≤ 1 := by
  unfold PolynomialSystems.MatrixPadding.identityPad
  split
  · split
    · exact hA _ _
    · decide
  · split <;> first | decide | (split <;> decide)

/-- The identity-padded tensor matrix still has entries of absolute value at most one when both
child matrices do. -/
theorem signTensorQueryMatrix_natAbs_le {m n left right : ℕ}
    (hl : m ≤ left) (hr : n ≤ right)
    (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ 1) (hB : ∀ i j, (B i j).natAbs ≤ 1)
    (i j : Fin (left * right)) :
    (signTensorQueryMatrix hl hr A B i j).natAbs ≤ 1 := by
  simp only [signTensorQueryMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Int.natAbs_mul]
  exact (Nat.mul_le_mul (identityPad_natAbs_le hl A hA _ _)
    (identityPad_natAbs_le hr B hB _ _)).trans_eq (by decide)

/-- A powered upper bound on the number of sample points gives a common signed Cramer capacity. -/
theorem signCramerCountFits {X : Type*} [Fintype X] {q m bound : ℕ}
    (hsize : Fintype.card X ≤ 2 ^ bound) (hbits : (m + bound) * m + 1 < 2 ^ q)
    (A : Matrix (Fin m) (Fin m) ℤ) (hA : ∀ i j, (A i j).natAbs ≤ 1)
    (label : X → Fin m) (b : Fin m → ℤ) (hb : ∀ i, b i = ∑ x, A i (label x)) (j : Fin m) :
    signedWordFits (2 ^ q) (A.cramer b j) := by
  have hB (i : Fin m) : (b i).natAbs ≤ 2 ^ bound := by
    rw [hb]
    refine (intMagnitudeMeasure.weight_sum_le _ _).trans ?_
    apply le_trans _ hsize
    calc
      _ ≤ ∑ _ : X, 1 := Finset.sum_le_sum fun x _ => hA i (label x)
      _ = _ := by simp
  rw [Matrix.cramer_apply]
  apply intDeterminant_fits hbits
  intro i k
  rw [← Int.natCast_natAbs]
  have h : (A.updateCol j b i k).natAbs ≤ 2 ^ bound := by
    by_cases he : k = j
    · rw [he, Matrix.updateCol_self]
      exact hB i
    · rw [Matrix.updateCol_ne he]
      exact (hA i k).trans (Nat.one_le_of_lt (Nat.two_pow_pos _))
  exact_mod_cast h

private theorem integerCramer_eq_zero_iff_fromCounts {X : Type*} [Fintype X] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (hA : IsUnit (A.map (Int.castRingHom ℚ)))
    (label : X → Fin m) (b : Fin m → ℤ) (hb : ∀ i, b i = ∑ x, A i (label x)) (j : Fin m) :
    A.cramer b j = 0 ↔ ¬ ∃ x, label x = j := by
  classical
  let f := Int.castRingHom ℚ
  let B := A.map f
  have hQ : f ∘ b = fun i => ∑ x, B i (label x) := by
    funext i
    simp only [B, Matrix.map_apply, Function.comp_apply, hb, map_sum]
  have hDet : (A.map f).cramer (f ∘ b) j = f (A.cramer b j) := by
    rw [Matrix.cramer_apply, Matrix.cramer_apply, RingHom.map_det, RingHom.mapMatrix_apply,
      Matrix.map_updateCol]
  have hMass := cramer_query_eq_zero_iff B hA label j
  rw [← hQ, hDet] at hMass
  have hZero : f (A.cramer b j) = 0 ↔ A.cramer b j = 0 :=
    map_eq_zero_iff f Int.cast_injective
  rw [← hZero, hMass]
  simp only [atomCount, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, not_exists]

/-- The linear moment queries select exactly the occupied columns after the
fixed active and padding blocks are assembled. -/
theorem signCramerFlags_fromCounts {X : Type*} [Fintype X] {q m : ℕ}
    (h : m + 1 ≤ 2 ^ q) (A : Matrix (Fin m) (Fin m) ℤ)
    (hA : IsUnit (A.map (Int.castRingHom ℚ)))
    (label : X → Fin m) (b : Fin m → ℤ) (hb : ∀ i, b i = ∑ x, A i (label x))
    (hbits : ∀ j, signedWordFits (2 ^ q) (A.cramer b j)) (i : Fin (2 ^ q)) :
    let hm := (Nat.le_succ m).trans h
    (signCramerFlags q m).circuit.eval
      (signCramerInputs (integerMatrixWord hm A) (paddedSignMoments b)) i =
    if hi : i.val < m then @decide (∃ x, label x = ⟨i.val, hi⟩) (Classical.propDecidable _)
      else false := by
  intro hm
  rw [signCramerFlags_integer h A b hbits i]
  by_cases hi : i.val < m
  · rw [dite_eq_left hi, dite_eq_left hi]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (not_congr (integerCramer_eq_zero_iff_fromCounts A hA label b hb _)).trans not_not
  · rw [dite_eq_right hi, dite_eq_right hi]

/-- For two valid child tables, the physical tensor Cramers select every joint atom. -/
theorem signTensorCramerFlags_fromTables {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]
    {l : X → I → SignType} {r : X → J → SignType} (L : CompressedSignTable l)
      (R : CompressedSignTable r)
    {left right q bound : ℕ} (hl : L.size ≤ left) (hr : R.size ≤ right)
    (h : left * right + 1 ≤ 2 ^ q) (hsize : Fintype.card X ≤ 2 ^ bound)
    (hbits : (left * right + bound) * (left * right) + 1 < 2 ^ q)
    (b : Fin (left * right) → ℤ) (i : Fin (2 ^ q)) :
    let A := signTensorQueryMatrix hl hr (integerTernaryQueryMatrix L.query L.pattern)
      (integerTernaryQueryMatrix R.query R.pattern)
    let label := fun x => signTensorLabel hl hr (L.label x) (R.label x)
    let width := (Nat.le_succ (left * right)).trans h
    (∀ row, b row = ∑ x, A row (label x)) →
      (signCramerFlags q (left * right)).circuit.eval
        (signCramerInputs (integerMatrixWord width A) (paddedSignMoments b)) i =
      if hi : i.val < left * right then
        @decide (∃ x, label x = ⟨i.val, hi⟩) (Classical.propDecidable _)
      else false := by
  intro A label width hMom
  have hA : IsUnit (A.map (Int.castRingHom ℚ)) := by
    change IsUnit ((signTensorQueryMatrix hl hr (integerTernaryQueryMatrix L.query L.pattern)
      (integerTernaryQueryMatrix R.query R.pattern)).map (Int.castRingHom ℚ))
    rw [map_signTensorQueryMatrix, map_integerTernaryQueryMatrix, map_integerTernaryQueryMatrix]
    exact isUnit_signTensorQueryMatrix hl hr _ _ L.query_unit R.query_unit
  have hAbs : ∀ a c, (A a c).natAbs ≤ 1 :=
    signTensorQueryMatrix_natAbs_le hl hr _ _ (integerTernaryQueryMatrix_natAbs_le L.query
      L.pattern)
      (integerTernaryQueryMatrix_natAbs_le R.query R.pattern)
  exact signCramerFlags_fromCounts h A hA label b hMom
    (signCramerCountFits hsize hbits A hAbs label b hMom) i

end RelativizedClasses
