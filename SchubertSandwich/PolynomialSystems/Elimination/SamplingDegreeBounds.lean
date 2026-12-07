import SchubertSandwich.PolynomialSystems.Elimination.SamplingShape

/-! # The univariate degree caps of the sampling family -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [CommRing K] {m n d : ℕ}

private theorem projectToUnivariate_natDegree_le {ι : Type*} (u : ι → K)
    (R : MvPolynomial (Option ι) K) :
    (projectToUnivariate u R).natDegree ≤ R.totalDegree := by
  unfold projectToUnivariate
  rw [← Nat.one_mul R.totalDegree]
  refine natDegree_substitute_le R le_rfl _ (fun i => ?_)
  cases i
  · exact Polynomial.natDegree_X_le
  · rw [projectiveLift_some, Polynomial.natDegree_C]
    exact Nat.zero_le _

/-- The extra-coordinate readout and relabeling cannot increase degree. -/
theorem sampleResultantCoefficient_degree_le (g : Fin m → MvPolynomial (Fin n) K)
    (s : SamplingShape m n d) : (sampleResultantCoefficient g s).totalDegree ≤ sampleFactorBound n
      d := by
  unfold sampleResultantCoefficient projectedGradientCoefficient dropLiftCoefficient
  apply (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans
  apply (totalDegree_rename_le _ _).trans
  exact (Finset.sup_mono (support_nestedCoefficient_subset _ _ _)).trans
    (symbolicResultant_degree _ _).totalDegree_le

/-- The parameter polynomial has degree at most the number of projective factors. -/
theorem sampleParameterPolynomial_degree_le (g : Fin m → MvPolynomial (Fin n) K)
    (s : SamplingShape m n d) : (sampleParameterPolynomial g s).natDegree ≤ sampleFactorBound n d :=
  (projectToUnivariate_natDegree_le _ _).trans (sampleResultantCoefficient_degree_le g s)

/-- Every Taylor-chart coordinate has the same common degree cap. -/
theorem sampleChartCoordinates_degree_le (g : Fin m → MvPolynomial (Fin n) K)
    (s : SamplingShape m n d) (i : Option (Fin n)) :
    (sampleChartCoordinates g s i).natDegree ≤ sampleFactorBound n d := by
  cases i
  · unfold sampleChartCoordinates projectedChart
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_hasseDeriv_le _ _).trans
      ((Nat.sub_le _ _).trans (sampleParameterPolynomial_degree_le g s)))
  · unfold sampleChartCoordinates projectedChart
    exact (Polynomial.natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans
      ((projectToUnivariate_natDegree_le _ _).trans ((pderiv_totalDegree_lt _ _).trans
        ((Nat.sub_le _ _).trans (sampleResultantCoefficient_degree_le g s)))))

/-- The degree of an original test is multiplied by the chart degree cap. -/
theorem sampleChartTest_degree_le (g : Fin m → MvPolynomial (Fin n) K)
    (s : SamplingShape m n d) (i : Fin m) :
    (sampleChartTest g s i).natDegree ≤ sampleFactorBound n d * d := by
  apply natDegree_homogeneous_substitute_le
  · exact homogenizeAt_isHomogeneous d (g i)
  · exact sampleChartCoordinates_degree_le g s

end PolynomialSystems
