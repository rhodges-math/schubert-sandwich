import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.FlattenFeasibilityLine
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Polynomial.PencilDegree
import SchubertSandwich.PolynomialSystems.Elimination.SplitBaseDegree
import SchubertSandwich.PolynomialSystems.Elimination.MagnitudeSubstitution

/-! # Degree and coefficient weight when flattening a chart polynomial -/

namespace PolynomialSystems

open MvPolynomial
open scoped Polynomial

private abbrev Flat (n : ℕ) := MvPolynomial (Fin n) ℤ

/-- The parameter degree adds to the largest base coefficient degree. -/
theorem flattenUnivariate_degree_le_of_coeff {b B : ℕ} (p : (Flat b)[X])
    (h : ∀ i, (p.coeff i).totalDegree ≤ B) :
    (flattenUnivariate b p).totalDegree ≤ B + p.natDegree := by
  conv_lhs => rw [p.as_sum_support, map_sum]
  apply totalDegree_finsetSum_le
  intro i hi
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, flattenUnivariate_C_eq_rename,
    flattenUnivariate_X_eq]
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add ((totalDegree_rename_le _ _).trans (h i))
  exact (totalDegree_pow _ _).trans (by
    rw [totalDegree_X, Nat.mul_one]
    exact Polynomial.le_natDegree_of_mem_supp _ hi)

/-- Flattening one variable preserves the coefficient weight budget. -/
theorem flattenUnivariate_weight_le {b : ℕ} (p : (Flat b)[X]) :
    (intMagnitudeMeasure.mvCoefficients (Fin (b + 1))).weight (flattenUnivariate b p) ≤
      ((intMagnitudeMeasure.mvCoefficients (Fin b)).polyCoefficients).weight p := by
  let M := intMagnitudeMeasure
  let D := M.mvCoefficients (Fin b)
  let E := M.mvCoefficients (Fin (b + 1))
  conv_lhs => rw [p.as_sum_support, map_sum]
  rw [D.polyWeight_eq_sum]
  apply (E.weight_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, flattenUnivariate_C_eq_rename,
    flattenUnivariate_X_eq]
  have hX : E.weight ((X (0 : Fin (b + 1)) : Flat (b + 1)) ^ i) ≤ 1 :=
    (E.weight_pow_le _ _).trans (by rw [M.mvWeight_X, one_pow])
  exact (E.weight_mul _ _).trans
    ((Nat.mul_le_mul (M.mvWeight_rename_le _ _) hX).trans_eq (Nat.mul_one _))

/-- The affine interpolation's weight accounts for its constant and linear terms. -/
theorem flatPolynomialLine_weight_le {n : ℕ} (p r : Flat n) :
    (intMagnitudeMeasure.mvCoefficients (Fin (n + 1))).weight (flatPolynomialLine p r) ≤
      2 * (intMagnitudeMeasure.mvCoefficients (Fin n)).weight p +
        (intMagnitudeMeasure.mvCoefficients (Fin n)).weight r := by
  let M := intMagnitudeMeasure.mvCoefficients (Fin n)
  let D := M.polyCoefficients
  let P := Polynomial.C p + Polynomial.C (r - p) * Polynomial.X
  apply (flattenUnivariate_weight_le P).trans
  change D.weight P ≤ 2 * M.weight p + M.weight r
  unfold P
  apply (D.weight_add _ _).trans
  rw [M.polyWeight_C]
  have h := (D.weight_mul (Polynomial.C (r - p)) Polynomial.X).trans (by
    rw [M.polyWeight_C, M.polyWeight_X, Nat.mul_one])
  have h' := Nat.add_le_add_left (h.trans (M.weight_sub_le r p)) (M.weight p)
  exact h'.trans_eq (by omega)

private theorem split_flattenStationarity {n b : ℕ} (p : MvPolynomial (Fin n) ((Flat b)[X])) :
    splitBlockPolynomial (stationarityVariableOrder n b).symm (flattenStationarity n b p) =
      map (flattenUnivariate b) p := by
  let E := sumRingEquiv ℤ (Fin n) (Fin (b + 1))
  let e := stationarityVariableOrder n b
  change E (rename e.symm (rename e (E.symm (map (flattenUnivariate b) p)))) = _
  have he : (e.symm : _ → _) ∘ (e : _ → _) = id := funext e.symm_apply_apply
  rw [rename_rename, he, rename_id_apply, RingEquiv.apply_symm_apply]

/-- Extracting one fiber coefficient of a flattened polynomial cannot raise its degree. -/
theorem flattenStationarity_coeff_degree_le {n b : ℕ} (p : MvPolynomial (Fin n) ((Flat b)[X]))
    (e : Fin n →₀ ℕ) : (flattenUnivariate b (p.coeff e)).totalDegree ≤ (flattenStationarity n b
      p).totalDegree := by
  rw [← coeff_map, ← split_flattenStationarity]
  exact ((mvTotalDegreeMeasure (Fin (b + 1)) ℤ).mvCoeff_degree_le _ _).trans
    (splitBlockPolynomial_baseDegree_le _ _)

/-- Extracting one fiber coefficient of a flattened polynomial cannot raise its weight. -/
theorem flattenStationarity_coeff_weight_le {n b : ℕ} (p : MvPolynomial (Fin n) ((Flat b)[X]))
    (e : Fin n →₀ ℕ) :
    (intMagnitudeMeasure.mvCoefficients (Fin (b + 1))).weight (flattenUnivariate b (p.coeff e)) ≤
      (intMagnitudeMeasure.mvCoefficients (Fin (n + b + 1))).weight (flattenStationarity n
        b p) := by
  rw [← coeff_map, ← split_flattenStationarity]
  exact ((intMagnitudeMeasure.mvCoefficients (Fin (b + 1))).mvWeight_coeff_le _ _).trans
    (intMagnitudeMeasure.splitBlockPolynomial_weight_le _ _)

end PolynomialSystems
