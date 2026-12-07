import SchubertSandwich.PolynomialSystems.Elimination.SamplingDegreeBounds
import SchubertSandwich.PolynomialSystems.Elimination.ProjectionRankTests

/-! # Projection tests for continuing samples over a base region -/

namespace PolynomialSystems

open MvPolynomial

/-- The three kinds of univariate tests are the derivative, the denominator,
and the homogenized signs of the original constraints. -/
abbrev SamplingTestTarget (m : ℕ) := Option (Option (Fin m))

/-- The degree cap covers chart substitution as well as the parameter derivative. -/
abbrev sampleTestDegreeBound (n d : ℕ) : ℕ := sampleFactorBound n d * max 1 d

/-- Addresses for sample coefficients, test coefficients, and all possible
Sylvester Gram coefficients. -/
inductive SamplingProjectionAddress (m n d : ℕ) where
  | parameterCoeff (k : Fin (sampleFactorBound n d + 1))
  | testCoeff (test : SamplingTestTarget m) (k : Fin (sampleTestDegreeBound n d + 1))
  | gramCoeff (test : SamplingTestTarget m) (a : Fin (sampleFactorBound n d + 1))
      (b : Fin (sampleTestDegreeBound n d + 1)) (k : Fin (sampleFactorBound n d +
        sampleTestDegreeBound n d + 1))

variable {K : Type*} [CommRing K] {m n d : ℕ}

/-- Each auxiliary target chooses the derivative, denominator, or a substituted input test. -/
noncomputable def samplingTestPolynomial (g : Fin m → MvPolynomial (Fin n) K)
    (s : SamplingShape m n d) : SamplingTestTarget m → Polynomial K
  | none => (sampleParameterPolynomial g s).derivative
  | some none => sampleChartCoordinates g s none
  | some (some i) => sampleChartTest g s i

/-- This fixed degree cap covers every target in the projection. -/
theorem samplingTestPolynomial_natDegree_le (g : Fin m → MvPolynomial (Fin n) K)
    (s : SamplingShape m n d) (a : SamplingTestTarget m) :
    (samplingTestPolynomial g s a).natDegree ≤ sampleTestDegreeBound n d := by
  have hCap : sampleFactorBound n d ≤ sampleTestDegreeBound n d := by
    rw [← Nat.mul_one (sampleFactorBound n d)]
    exact Nat.mul_le_mul_left _ (le_max_left _ _)
  rcases a with _ | (_ | i)
  · exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans
      ((sampleParameterPolynomial_degree_le g s).trans hCap))
  · exact (sampleChartCoordinates_degree_le g s none).trans hCap
  · exact (sampleChartTest_degree_le g s i).trans (Nat.mul_le_mul_left _ (le_max_right _ _))

/-- The projected base constraints are built from the fixed family of charts. -/
noncomputable def samplingProjectionTest (g : Fin m → MvPolynomial (Fin n) K)
    (s : SamplingShape m n d) : SamplingProjectionAddress m n d → K
  | .parameterCoeff k => (sampleParameterPolynomial g s).coeff k.val
  | .testCoeff t k => (samplingTestPolynomial g s t).coeff k.val
  | .gramCoeff t a b k => sylvesterGramCoeff (sampleParameterPolynomial g s)
      (samplingTestPolynomial g s t) a.val b.val k.val

/-- Auxiliary test construction commutes with mapping the coefficient ring. -/
theorem map_samplingTestPolynomial {L : Type*} [CommRing L] (φ : K →+* L)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) (t : SamplingTestTarget m) :
    (samplingTestPolynomial g s t).map φ = samplingTestPolynomial (fun i => map φ (g i)) s t := by
  rcases t with _ | (_ | i)
  · simp only [samplingTestPolynomial, ← Polynomial.derivative_map, map_sampleParameterPolynomial]
  · exact map_sampleChartCoordinates φ g s none
  · exact map_sampleChartTest φ g s i

/-- The projected test commutes with mapping the coefficient ring. -/
theorem map_samplingProjectionTest {L : Type*} [CommRing L] (φ : K →+* L)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) (addr :
      SamplingProjectionAddress m n d) :
    φ (samplingProjectionTest g s addr) = samplingProjectionTest (fun i => map φ (g i)) s addr := by
  cases addr <;> simp only [samplingProjectionTest, ← Polynomial.coeff_map,
    map_sampleParameterPolynomial,
    map_samplingTestPolynomial, map_sylvesterGramCoeff]

end PolynomialSystems
