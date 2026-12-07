import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.ActiveGradientRows
import SchubertSandwich.PolynomialSystems.Elimination.StationarityPolynomial
import Mathlib.LinearAlgebra.Matrix.Block

/-! # A fixed-order Gram determinant with inactive gradient slots -/

namespace PolynomialSystems

open MvPolynomial Matrix

variable {α K : Type*} [Fintype α] [CommRing K]

/-- Extend the active matrix by the identity on the complementary slots. -/
noncomputable def extendActiveSquare (active : α → Prop)
    (A : Matrix {i // active i} {i // active i} K) : Matrix α α K := by
  classical
  exact fun i j =>
    if hi : active i then if hj : active j then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if active j then 0 else if i = j then 1 else 0

open scoped Classical in
/-- Adding inactive identity slots preserves the determinant. -/
theorem extendActiveSquare_det [DecidableEq α] (active : α → Prop)
    (A : Matrix {i // active i} {i // active i} K) :
    (extendActiveSquare active A).det = A.det := by
  classical
  let U := {i // ¬active i}
  let e := Equiv.sumCompl active
  let M := extendActiveSquare active A
  have he : M.submatrix e e = fromBlocks A 0 0 (1 : Matrix U U K) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    all_goals simp [M, e, extendActiveSquare, i.property, j.property]
    simp only [Matrix.one_apply, Subtype.coe_inj]
  calc
    M.det = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
    _ = _ := by rw [he, det_fromBlocks_zero₂₁, det_one, mul_one]

variable {m slots : ℕ}

/-- The objective is always present and each extra row is included once. -/
def activeGradientSlot (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    Option (Fin slots) → Prop :=
  fun i => i.elim True (firstActiveRow rows)

private noncomputable def gradientSlotEquiv (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    Option {j // j ∈ addressedActiveSet rows} ≃ {i // activeGradientSlot rows i} where
  toFun i :=
    match i with
    | none => ⟨none, trivial⟩
    | some j => ⟨some ((activeRowEquiv rows).symm j).val, ((activeRowEquiv rows).symm j).property⟩
  invFun i :=
    match h : i.val with
    | none => none
    | some j => some (activeRowEquiv rows ⟨j, by
      have hj := i.property
      change activeGradientSlot rows i.val at hj
      rw [h] at hj
      exact hj⟩)
  left_inv := by
    rintro (_ | j)
    · rfl
    · change some (activeRowEquiv rows ((activeRowEquiv rows).symm j)) = some j
      rw [Equiv.apply_symm_apply]
  right_inv := by
    rintro ⟨(_ | i), h⟩
    · rfl
    · apply Subtype.ext
      simp

variable {σ : Type*}

private noncomputable def gradientRowPolynomial
    (f : MvPolynomial σ K) (g : LiftedSignTest (Fin m) → MvPolynomial σ K)
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) (i : Option (Fin slots)) :
    MvPolynomial σ K :=
  i.elim f (fun j => (rows j).elim 0 g)

private theorem gradientRowPolynomial_equiv (f : MvPolynomial σ K)
    (g : LiftedSignTest (Fin m) → MvPolynomial σ K)
    (rows : Fin slots → Option (LiftedSignTest (Fin m)))
    (i : Option {j // j ∈ addressedActiveSet rows}) :
    gradientRowPolynomial f g rows ((gradientSlotEquiv rows) i).val =
      i.elim f (fun j => g j.val) := by
  rcases i with _ | i
  · rfl
  · let j := (activeRowEquiv rows).symm i
    have h := activeRowEquiv_row rows j
    rw [Equiv.apply_symm_apply] at h
    change (rows j.val).elim 0 g = g i.val
    rw [h]
    rfl

variable [Fintype σ]


private noncomputable def activeGradientGram
    (f : MvPolynomial σ K) (g : LiftedSignTest (Fin m) → MvPolynomial σ K)
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    Matrix {i // activeGradientSlot rows i} {i // activeGradientSlot rows i} (MvPolynomial σ K) :=
  Matrix.of fun i j => ∑ x : σ, pderiv x (gradientRowPolynomial f g rows i.val) *
    pderiv x (gradientRowPolynomial f g rows j.val)

private theorem activeGradientGram_submatrix
    (f : MvPolynomial σ K) (g : LiftedSignTest (Fin m) → MvPolynomial σ K)
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    (activeGradientGram f g rows).submatrix (gradientSlotEquiv rows) (gradientSlotEquiv rows) =
      let P := stationarityGradientMatrix f g (addressedActiveSet rows)
      P * P.transpose := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, activeGradientGram, Matrix.of_apply,
    gradientRowPolynomial_equiv, Matrix.mul_apply, Matrix.transpose_apply]
  rfl

/-- Compute the gradient Gram block directly from the padded row slots. -/
noncomputable def paddedGradientGram
    (f : MvPolynomial σ K) (g : LiftedSignTest (Fin m) → MvPolynomial σ K)
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    Matrix (Option (Fin slots)) (Option (Fin slots)) (MvPolynomial σ K) :=
  extendActiveSquare (activeGradientSlot rows) (activeGradientGram f g rows)

open scoped Classical in
private theorem activeGradientGram_det
    (f : MvPolynomial σ K) (g : LiftedSignTest (Fin m) → MvPolynomial σ K)
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    (activeGradientGram f g rows).det =
      let P := stationarityGradientMatrix f g (addressedActiveSet rows)
      (P * P.transpose).det := by
  classical
  let e := gradientSlotEquiv rows
  let G := activeGradientGram f g rows
  have h := Matrix.det_submatrix_equiv_self e G
  exact h.symm.trans (congrArg Matrix.det (activeGradientGram_submatrix f g rows))

open scoped Classical in
/-- The fixed slot order and identity completion do not change the Gram determinant. -/
theorem paddedGradientGram_det (f : MvPolynomial σ K)
    (g : LiftedSignTest (Fin m) → MvPolynomial σ K)
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    (paddedGradientGram f g rows).det =
      let P := stationarityGradientMatrix f g (addressedActiveSet rows)
      (P * P.transpose).det := by
  rw [paddedGradientGram, extendActiveSquare_det]
  apply activeGradientGram_det

open scoped Classical in
/-- The objective row and the first occurrence of every active constraint.
All other rows have zero polynomial. -/
noncomputable def indexedGradientRow (f : MvPolynomial σ K)
    (g : LiftedSignTest (Fin m) → MvPolynomial σ K) (rows : Fin slots → Option (LiftedSignTest
      (Fin m)))
    (i : Option (Fin slots)) : MvPolynomial σ K :=
  if activeGradientSlot rows i then gradientRowPolynomial f g rows i else 0

open scoped Classical in
/-- The physical square matrix consists of the gradient products and a unit
diagonal in the unused slots. -/
theorem paddedGradientGram_entry (f : MvPolynomial σ K)
    (g : LiftedSignTest (Fin m) → MvPolynomial σ K) (rows : Fin slots → Option (LiftedSignTest
      (Fin m)))
    (i j : Option (Fin slots)) :
    (paddedGradientGram f g rows) i j =
      (∑ x : σ, pderiv x (indexedGradientRow f g rows i) * pderiv x (indexedGradientRow f g
        rows j)) +
        if ¬activeGradientSlot rows i ∧ i = j then 1 else 0 := by
  classical
  by_cases hi : activeGradientSlot rows i <;> by_cases hj : activeGradientSlot rows j
  · simp only [paddedGradientGram, extendActiveSquare, hi, hj, dite_true, indexedGradientRow,
      ite_true, activeGradientGram, Matrix.of_apply, not_true_eq_false, false_and, ite_false,
        add_zero]
  · simp only [paddedGradientGram, extendActiveSquare, hi, hj, dite_true, dite_false,
    indexedGradientRow,
      ite_true, ite_false, map_zero, mul_zero, Finset.sum_const_zero, not_true_eq_false,
        false_and, zero_add]
  · have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp only [paddedGradientGram, extendActiveSquare, hi, hj, hne, dite_false, indexedGradientRow,
      ite_true, ite_false, map_zero, zero_mul, Finset.sum_const_zero, and_false, zero_add]
  · simp only [paddedGradientGram, extendActiveSquare, hi, hj, indexedGradientRow, dite_false,
    ite_false,
      map_zero, zero_mul, Finset.sum_const_zero, not_false_eq_true, true_and, zero_add]
    by_cases h : i = j <;> simp only [h, ite_true, ite_false]

end PolynomialSystems
