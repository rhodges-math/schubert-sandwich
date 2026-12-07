import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityFlatten
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.GradientEquations
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.AffineResultant
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.FlattenLiftedFiber
import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds

/-! # Coefficients of the flattened outer gradient pencil -/

namespace PolynomialSystems

open MvPolynomial
open scoped Polynomial

private abbrev Flat (n : ℕ) := MvPolynomial (Fin n) ℤ

private theorem pderiv_line {σ K : Type*} [CommRing K] (i : σ) (p r : MvPolynomial σ K) :
    pderiv i (polynomialLine p r) = polynomialLine (pderiv i p) (pderiv i r) := by
  unfold polynomialLine
  rw [map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, map_sub]
  simp only [← pderiv_map]

private theorem polynomialLine_spatialCoefficient {σ K : Type*} [CommRing K]
    (p r : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (polynomialLine p r).coeff e =
      Polynomial.C (p.coeff e) + Polynomial.C (r.coeff e - p.coeff e) * Polynomial.X := by
  simp only [polynomialLine, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_sub,
    coeff_map, map_sub]
  rw [mul_comm Polynomial.X]

/-- The two coefficient polynomials of the spatial derivatives form the
outer affine interpolation at each retained monomial. -/
theorem flatGradientEquationCoefficient_eq {n b : ℕ}
    (p : MvPolynomial (Fin n) ((Flat b)[X])) (r : MvPolynomial (Fin n) (Flat b))
    (i : Fin n) (e : Fin n →₀ ℕ) :
    ((flatGradientEquations p r i).coeff e) =
      rename (resultantVariableOrder n b ∘ Sum.inr)
        (flatPolynomialLine (flattenUnivariate b ((pderiv i p).coeff e))
          (flattenUnivariate b ((pderiv i (map Polynomial.C r)).coeff e))) := by
  unfold flatGradientEquations gradientPencil
  rw [coeff_map, coeff_map, flattenResultant_C, pderiv_line, polynomialLine_spatialCoefficient]
  unfold resultantParameterEmbedding flatPolynomialLine
  rw [RingHom.comp_apply]
  apply congrArg (fun z : Flat (b + 2) => rename (resultantVariableOrder n b ∘ Sum.inr) z)
  change flattenUnivariate (b + 1)
      ((Polynomial.C ((pderiv i p).coeff e) +
        Polynomial.C ((pderiv i (map Polynomial.C r)).coeff e - (pderiv i p).coeff e) *
          Polynomial.X).map
        (flattenUnivariate b)) = _
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X,
    map_sub]

/-- A coefficient of the flattened pencil has the maximum flat degree plus
one and the derivative and interpolation weight budget. -/
theorem flatGradientEquationCoefficient_bounds {n b D W : ℕ}
    (p : MvPolynomial (Fin n) ((Flat b)[X])) (r : MvPolynomial (Fin n) (Flat b))
    (hp : (flattenStationarity n b p).totalDegree ≤ D)
    (hr : (flattenStationarity n b (map Polynomial.C r)).totalDegree ≤ D)
    (hpW : WithinExponent W ((intMagnitudeMeasure.mvCoefficients (Fin (n + b + 1))).weight
      (flattenStationarity n b p)))
    (hrW : WithinExponent W ((intMagnitudeMeasure.mvCoefficients (Fin (n + b + 1))).weight
      (flattenStationarity n b (map Polynomial.C r))))
    (i : Fin n) (e : Fin n →₀ ℕ) :
    let F := (flatGradientEquations p r i).coeff e
    F.totalDegree ≤ D + 1 ∧
      WithinExponent (D + W + 2) ((intMagnitudeMeasure.mvCoefficients (Fin (n + 1 + (b +
        2)))).weight F) := by
  intro F
  let M := intMagnitudeMeasure
  let f := flattenUnivariate b ((pderiv i p).coeff e)
  let g := flattenUnivariate b ((pderiv i (map Polynomial.C r)).coeff e)
  have hD (P : MvPolynomial (Fin n) ((Flat b)[X])) (h : (flattenStationarity n b P).totalDegree
    ≤ D) :
      (flattenUnivariate b ((pderiv i P).coeff e)).totalDegree ≤ D := by
    apply (flattenStationarity_coeff_degree_le _ _).trans
    rw [flattenStationarity_pderiv]
    exact ((pderiv_totalDegree_lt _ _).trans (Nat.sub_le _ _)).trans h
  have hWeight (P : MvPolynomial (Fin n) ((Flat b)[X]))
      (h : (flattenStationarity n b P).totalDegree ≤ D)
      (hW : WithinExponent W ((M.mvCoefficients _).weight (flattenStationarity n b P))) :
      WithinExponent (D + W) ((M.mvCoefficients (Fin (b + 1))).weight
        (flattenUnivariate b ((pderiv i P).coeff e))) := by
    apply ((WithinExponent.self D).mul hW).narrow
    apply (flattenStationarity_coeff_weight_le _ _).trans
    rw [flattenStationarity_pderiv]
    exact (M.mvWeight_pderiv_le _ _).trans (Nat.mul_le_mul h le_rfl)
  have hEq : F = rename (resultantVariableOrder n b ∘ Sum.inr) (flatPolynomialLine f g) :=
    flatGradientEquationCoefficient_eq p r i e
  rw [hEq]
  constructor
  · exact (totalDegree_rename_le _ _).trans ((flatPolynomialLine_degree_le _ _).trans
      (Nat.add_le_add_right (max_le (hD p hp) (hD _ hr)) 1))
  · have hTwo : WithinExponent 1 2 := le_rfl
    have hLine := ((hTwo.mul (hWeight p hp hpW)).add (hWeight _ hr hrW)).mono
      (by omega : max (1 + (D + W)) (D + W) + 1 ≤ D + W + 2)
    exact hLine.narrow ((M.mvWeight_rename_le _ _).trans (flatPolynomialLine_weight_le _ _))

/-- The pure-power perturbation has integral unit coefficients before and after flattening. -/
theorem flattenStationarity_purePowers_bounds (n b d : ℕ) :
    let P := flattenStationarity n b (map Polynomial.C (negativePurePowers (K := Flat b) (n
      := n) d))
    P.totalDegree ≤ d ∧ (intMagnitudeMeasure.mvCoefficients (Fin (n + b + 1))).weight P ≤ n := by
  intro P
  let D := intMagnitudeMeasure.mvCoefficients (Fin (n + b + 1))
  have h : P = -∑ i : Fin n, (X (i.castAdd b).succ : Flat (n + b + 1)) ^ d := by
    dsimp only [P]
    rw [flattenStationarity_map_C]
    simp only [negativePurePowers, map_neg, map_sum, map_pow, flattenFiber_X, rename_X]
  rw [h, totalDegree_neg, D.weight_neg]
  constructor
  · apply totalDegree_finsetSum_le
    intro i _
    exact (isHomogeneous_X_pow _ _).totalDegree_le
  · apply (D.weight_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℕ) := Finset.sum_le_sum (fun i _ =>
        (D.weight_pow_le _ _).trans_eq (by rw [intMagnitudeMeasure.mvWeight_X, one_pow]))
      _ = _ := by simp

end PolynomialSystems
