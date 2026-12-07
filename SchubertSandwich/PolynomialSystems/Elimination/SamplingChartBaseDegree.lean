import SchubertSandwich.PolynomialSystems.Elimination.SamplingBaseDegree
import SchubertSandwich.PolynomialSystems.Elimination.SamplingProjectionTests

/-! # Degree in the base variables of the univariate charts and their tests -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [CommRing K] {m n d : ℕ}

private theorem projectToUnivariate_baseDegree_le (D : DegreeMeasure K)
    (p : MvPolynomial (Option (Fin n)) K) (a : ℕ) :
    D.polyCoeffDegree (projectToUnivariate (momentDirection a) p) ≤ D.mvCoeffDegree p := by
  let u := projectiveLift Polynomial.X (fun j : Fin n => Polynomial.C (momentDirection a j : K))
  have hu (i : Option (Fin n)) : D.polyCoeffDegree (u i) ≤ 0 := by
    cases i with
    | none => exact D.polyCoeffDegree_X.le
    | some j =>
      apply (D.polyCoeffDegree_const_le _).trans
      apply (D.degree_pow _ _).trans
      rw [D.degree_natCast, Nat.mul_zero]
  exact (D.polyCoeffDegree_aeval_le p u 0 hu).trans_eq (by rw [Nat.mul_zero, Nat.add_zero])

/-- Direction substitution preserves the base-degree bound of the resultant. -/
theorem sampleParameterPolynomial_baseDegree_le (D : DegreeMeasure K)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) (B : ℕ)
    (hg : ∀ i, D.mvCoeffDegree (g i) ≤ B) :
    D.polyCoeffDegree (sampleParameterPolynomial g s) ≤ sampleBaseDegreeBound n d B :=
  (projectToUnivariate_baseDegree_le D _ _).trans (sampleResultantCoefficient_baseDegree_le D g s
    B hg)

/-- Both parts of a Taylor chart use only derivatives and a constant scaling. -/
theorem sampleChartCoordinates_baseDegree_le (D : DegreeMeasure K)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) (B : ℕ)
    (hg : ∀ i, D.mvCoeffDegree (g i) ≤ B) (j : Option (Fin n)) :
    D.polyCoeffDegree (sampleChartCoordinates g s j) ≤ sampleBaseDegreeBound n d B := by
  cases j with
  | none =>
    let E := D.polyCoefficients
    let a : K := (s.chartOrder.val + 1 : ℕ)
    let P := sampleParameterPolynomial g s
    change E.degree (Polynomial.C a * Polynomial.hasseDeriv (s.chartOrder.val + 1) P) ≤ _
    apply (E.degree_mul _ _).trans
    have h : E.degree (Polynomial.C a) ≤ 0 := (D.polyCoeffDegree_const_le _).trans
      (D.degree_natCast _).le
    rw [← Nat.zero_add (sampleBaseDegreeBound n d B)]
    exact Nat.add_le_add h ((D.polyCoeffDegree_hasseDeriv_le _ _).trans
      (sampleParameterPolynomial_baseDegree_le D g s B hg))
  | some j =>
    unfold sampleChartCoordinates projectedChart
    exact (D.polyCoeffDegree_hasseDeriv_le _ _).trans ((projectToUnivariate_baseDegree_le D _
      _).trans
      ((D.mvCoeffDegree_pderiv_le _ _).trans (sampleResultantCoefficient_baseDegree_le D g s B hg)))

private theorem mvCoeffDegree_monomial_le {σ : Type*} (D : DegreeMeasure K) (e : σ →₀ ℕ) (c : K) :
    D.mvCoeffDegree (monomial e c) ≤ D.degree c := by
  classical
  apply (D.mvCoeffDegree_le_iff _ _).mpr
  intro r
  rw [coeff_monomial]
  split
  · exact le_rfl
  · rw [D.degree_zero]
    exact Nat.zero_le _

private theorem homogenizeAt_baseDegree_le (D : DegreeMeasure K) (p : MvPolynomial (Fin n) K) (d :
  ℕ) :
    D.mvCoeffDegree (homogenizeAt d p) ≤ D.mvCoeffDegree p := by
  classical
  let E := D.mvCoefficients (Option (Fin n))
  unfold homogenizeAt
  apply E.degree_sum_le
  intro e _
  apply (E.degree_mul _ _).trans
  rw [← Nat.add_zero (D.mvCoeffDegree p)]
  exact Nat.add_le_add ((D.mvCoeffDegree_rename_le _ some (Option.some_injective _)).trans
    ((mvCoeffDegree_monomial_le D _ _).trans (D.mvCoeff_degree_le _ _)))
    ((E.degree_pow _ _).trans (by rw [show E.degree (X none) = 0 from D.mvCoeffDegree_X none,
      Nat.mul_zero]))

/-- A homogenized chart test substitutes coordinates of the common base degree. -/
theorem sampleChartTest_baseDegree_le (D : DegreeMeasure K)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) (B : ℕ)
    (hg : ∀ i, D.mvCoeffDegree (g i) ≤ B) (i : Fin m) :
    D.polyCoeffDegree (sampleChartTest g s i) ≤ B + d * sampleBaseDegreeBound n d B := by
  unfold sampleChartTest chartSignPolynomial
  apply (D.polyCoeffDegree_aeval_le _ _ _ (sampleChartCoordinates_baseDegree_le D g s B hg)).trans
  exact Nat.add_le_add ((homogenizeAt_baseDegree_le _ _ _).trans (hg i))
    (Nat.mul_le_mul_right _ (homogenizeAt_isHomogeneous _ _).totalDegree_le)

end PolynomialSystems
