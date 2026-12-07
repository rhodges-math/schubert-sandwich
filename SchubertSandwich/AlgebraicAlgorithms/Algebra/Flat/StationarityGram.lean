import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.FlattenStationarity
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.GradientGram

/-! # The flattened entries of the stationarity Gram matrix -/

namespace PolynomialSystems

open MvPolynomial Matrix
open scoped Classical

variable {n b m slots : ℕ} {K : Type*} [CommRing K]

private abbrev Coeff (b : ℕ) (K : Type*) [CommRing K] := Polynomial (MvPolynomial (Fin b) K)

/-- The active gradient matrix, using the inner-parameter-first coefficient order. -/
noncomputable def flatStationarityGradient (f : MvPolynomial (Fin n) (Coeff b K))
    (g : LiftedSignTest (Fin m) → MvPolynomial (Fin n) (Coeff b K))
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    Matrix (Option (Fin slots)) (Fin n) (MvPolynomial (Fin (n + b + 1)) K) :=
  Matrix.of fun i x => pderiv (stationarityVariableOrder n b (.inl x))
    (flattenStationarity n b (indexedGradientRow f g rows i))

/-- The extra identity entry is added only on an unused diagonal. -/
noncomputable def flatStationarityGram (f : MvPolynomial (Fin n) (Coeff b K))
    (g : LiftedSignTest (Fin m) → MvPolynomial (Fin n) (Coeff b K))
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    Matrix (Option (Fin slots)) (Option (Fin slots)) (MvPolynomial (Fin (n + b + 1)) K) :=
  let J := flatStationarityGradient f g rows
  J * J.transpose + Matrix.diagonal (fun i => if activeGradientSlot rows i then 0 else 1)

/-- The indexed matrix product and diagonal are exactly the mapped padded Gram block. -/
theorem map_paddedGradientGram (f : MvPolynomial (Fin n) (Coeff b K))
    (g : LiftedSignTest (Fin m) → MvPolynomial (Fin n) (Coeff b K))
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    (paddedGradientGram f g rows).map (flattenStationarity n b) = flatStationarityGram f g
      rows := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, paddedGradientGram_entry, map_add, map_sum]
  simp only [flatStationarityGram, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    flatStationarityGradient, Matrix.of_apply, map_mul, flattenStationarity_pderiv]
  congr 1
  by_cases hij : i = j
  · subst j
    by_cases hi : activeGradientSlot rows i <;>
      simp only [hi, not_true_eq_false, not_false_eq_true, false_and, true_and, ite_true, ite_false,
        map_zero, map_one, Matrix.diagonal_apply_eq]
  · simp only [hij, and_false, ite_false, map_zero, Matrix.diagonal_apply_ne _ hij]

end PolynomialSystems
