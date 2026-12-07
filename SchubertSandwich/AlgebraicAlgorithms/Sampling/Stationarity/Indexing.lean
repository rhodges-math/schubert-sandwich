import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.StationarityPolynomial

/-! # The objective at index zero in the flattened stationarity Gram matrix -/

namespace PolynomialSystems

open MvPolynomial Matrix
open scoped Classical

variable {n b m slots : ℕ} {K : Type*} [CommRing K]

private abbrev Coeff (b : ℕ) (K : Type*) [CommRing K] := Polynomial (MvPolynomial (Fin b) K)

/-- The objective comes first, followed by the addressed feasibility rows. -/
noncomputable def flatStationarityRow (f : MvPolynomial (Fin n) (Coeff b K))
    (g : LiftedSignTest (Fin m) → MvPolynomial (Fin n) (Coeff b K))
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) (i : Fin (slots + 1)) :
    MvPolynomial (Fin (n + b + 1)) K :=
  flattenStationarity n b (indexedGradientRow f g rows (_root_.finSuccEquiv slots i))

/-- The first flattened stationarity row is the objective polynomial. -/
@[simp]
theorem flatStationarityRow_zero (f : MvPolynomial (Fin n) (Coeff b K))
    (g : LiftedSignTest (Fin m) → MvPolynomial (Fin n) (Coeff b K))
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    flatStationarityRow f g rows 0 = flattenStationarity n b f := by
  simp [flatStationarityRow, indexedGradientRow, activeGradientSlot]
  rfl

/-- A subsequent flattened stationarity row is the indexed constraint polynomial. -/
@[simp]
theorem flatStationarityRow_succ (f : MvPolynomial (Fin n) (Coeff b K))
    (g : LiftedSignTest (Fin m) → MvPolynomial (Fin n) (Coeff b K))
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) (i : Fin slots) :
    flatStationarityRow f g rows i.succ = flattenStationarity n b (indexedGradientRow f g rows
      (some i)) := by
  rw [flatStationarityRow, finSuccEquiv_succ]

/-- Activate the objective and the first instance of each addressed constraint. -/
noncomputable def flatStationarityActive
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) (i : Fin (slots + 1)) : Bool :=
  decide (activeGradientSlot rows (_root_.finSuccEquiv slots i))

/-- The finite row indices agree with the circuit's objective-first layout. -/
noncomputable def flatStationarityGramFin (f : MvPolynomial (Fin n) (Coeff b K))
    (g : LiftedSignTest (Fin m) → MvPolynomial (Fin n) (Coeff b K))
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    Matrix (Fin (slots + 1)) (Fin (slots + 1)) (MvPolynomial (Fin (n + b + 1)) K) :=
  let p := flatStationarityRow f g rows
  let G (i : Fin (slots + 1)) (j : Fin n) := pderiv (stationarityVariableOrder n b (.inl j)) (p i)
  Matrix.of fun i j => (∑ x : Fin n, G i x * G j x) +
    if i = j ∧ flatStationarityActive rows i = false then 1 else 0

/-- The `Fin`-indexed stationarity Gram matrix reindexes both axes of the original Gram matrix. -/
theorem flatStationarityGramFin_eq (f : MvPolynomial (Fin n) (Coeff b K))
    (g : LiftedSignTest (Fin m) → MvPolynomial (Fin n) (Coeff b K))
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    flatStationarityGramFin f g rows =
      (flatStationarityGram f g rows).submatrix (_root_.finSuccEquiv slots) (_root_.finSuccEquiv
        slots) := by
  apply Matrix.ext
  intro i j
  simp only [flatStationarityGramFin, flatStationarityRow, flatStationarityGram,
    Matrix.submatrix_apply,
    Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      flatStationarityGradient]
  congr 1
  simp only [flatStationarityActive, decide_eq_false_iff_not]
  by_cases hij : i = j
  · subst j
    by_cases ha : activeGradientSlot rows (_root_.finSuccEquiv slots i) <;>
      simp only [ha, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true, ite_false,
        Matrix.diagonal_apply_eq]
  · rw [ite_eq_right (fun h => hij h.1), Matrix.diagonal_apply_ne _ ((_root_.finSuccEquiv
    slots).injective.ne hij)]

/-- The determinant and the non-objective squares reconstruct the stationarity polynomial. -/
theorem flatten_paddedStationarityPolynomial_fin (f : MvPolynomial (Fin n) (Coeff b K))
    (g : LiftedSignTest (Fin m) → MvPolynomial (Fin n) (Coeff b K))
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    flattenStationarity n b (paddedStationarityPolynomial f g rows) =
      (flatStationarityGramFin f g rows).det + ∑ i : Fin slots, (flatStationarityRow f g rows
        i.succ) ^ 2 := by
  rw [flatStationarityGramFin_eq, Matrix.det_submatrix_equiv_self,
    flatten_paddedStationarityPolynomial]
  simp only [flatStationarityRow_succ]

end PolynomialSystems
