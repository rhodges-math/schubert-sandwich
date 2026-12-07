import SchubertSandwich.PolynomialSystems.Elimination.SamplingProjectionTests
import SchubertSandwich.AlgebraicAlgorithms.Algebra.NamedChartRoots

/-! # Derivative signs and truth tests for a chart parameter -/

namespace PolynomialSystems

open MvPolynomial Polynomial

variable {m n d : ℕ}

/-- The derivative prefix names the parameter root and the remaining columns test the chart
point. -/
abbrev SamplingRootTest (m n d : ℕ) := Fin (sampleFactorBound n d + 1) ⊕ SamplingTestTarget m

/-- The univariate test selected by a root-test address for a given sampling shape. -/
noncomputable def samplingRootTestPolynomial {K : Type*} [CommRing K]
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) :
    SamplingRootTest m n d → Polynomial K :=
  Sum.elim (fun j => derivative^[j.val] (sampleParameterPolynomial g s)) (samplingTestPolynomial
    g s)

/-- Root-test polynomials commute with a homomorphism on their coefficient rings. -/
theorem map_samplingRootTestPolynomial {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) (j : SamplingRootTest m n d) :
    (samplingRootTestPolynomial g s j).map f = samplingRootTestPolynomial (fun i => map f
      (g i)) s j := by
  rcases j with j | j
  · simp only [samplingRootTestPolynomial, Sum.elim_inl, ← iterate_derivative_map,
    map_sampleParameterPolynomial]
  · exact map_samplingTestPolynomial f g s j

private theorem iterate_derivative_degree_le {K : Type*} [CommRing K] (p : Polynomial K) (j : ℕ) :
    (derivative^[j] p).natDegree ≤ p.natDegree := by
  induction j generalizing p with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (ih p))

/-- Every root-test polynomial fits the common sampling test degree bound. -/
theorem samplingRootTestPolynomial_degree_le {K : Type*} [CommRing K]
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) (j : SamplingRootTest m n d) :
    (samplingRootTestPolynomial g s j).natDegree ≤ sampleTestDegreeBound n d := by
  rcases j with j | j
  · change (derivative^[j.val] (sampleParameterPolynomial g s)).natDegree ≤ _
    refine (iterate_derivative_degree_le _ _).trans ((sampleParameterPolynomial_degree_le g
      s).trans ?_)
    exact (Nat.mul_one (sampleFactorBound n d)).symm.le.trans (Nat.mul_le_mul_left _
      (le_max_left _ _))
  · exact samplingTestPolynomial_natDegree_le g s j

/-- On a usable root the Thom prefix is exactly its stored name. -/
theorem samplingRootTest_thom (g : Fin m → MvPolynomial (Fin n) ℝ) (r : UsableChartRoot g d)
    (j : Fin (sampleFactorBound n d + 1)) :
    SignType.sign ((samplingRootTestPolynomial g r.1 (.inl j)).eval r.2.val) = (r.name g).2 j :=
  rfl

/-- A chart-test sign equals the corresponding input sign at the represented point. -/
theorem samplingRootTest_input_sign (g : Fin m → MvPolynomial (Fin n) ℝ) (r : UsableChartRoot g d)
    (he : Even d) (hG : ∀ i, (g i).totalDegree ≤ d) (i : Fin m) :
    SignType.sign ((samplingRootTestPolynomial g r.1 (.inr (some (some i)))).eval r.2.val) =
      SignType.sign (aeval (r.point g) (g i)) := by
  classical
  have hr := r.2.property
  simp only [samplingChartRoots, Finset.mem_filter] at hr
  exact sign_eval_chartSignPolynomial_real (g i) (hG i) he _ _ hr.2

end PolynomialSystems
