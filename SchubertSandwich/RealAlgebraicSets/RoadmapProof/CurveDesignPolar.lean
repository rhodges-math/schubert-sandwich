import SchubertSandwich.PolynomialSystems.Roadmaps.SamplingPolarRelations
import SchubertSandwich.PolynomialSystems.Roadmaps.ParametricPowerElimination
import SchubertSandwich.PolynomialSystems.Roadmaps.ParameterizedPolarRows
import SchubertSandwich.RealAlgebraicSets.Roadmaps.BivariateStandardPart
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RealClosed

/-! # Real coordinate equations for limits of polar points

The monic power relations of the polar system give equations for its free coordinates. Taking
standard parts gives real coordinate equations for the limit points.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set MvPolynomial PolynomialSystems RealAlgebraicSets

/-- The exponents of the monic power relations of a polar system. -/
def polarExponents (k d : ℕ) : Fin (k + 1) → ℕ := Fin.cons d (fun _ : Fin k => d - 1)

/-- **Polar coordinates over fields.** Over any field of characteristic zero, every free coordinate of a point of the
parametrized polar system satisfies one monic equation whose coefficients are polynomials in the
first coordinate. -/
theorem exists_polar_coordinate_eliminant {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (P : MvPolynomial (Fin (k + 2)) K) {a : K} (ha : a ≠ 0) (b M c : K) {d : ℕ} (hd : 2 < d)
    (hP : P.totalDegree < d) (i : Fin (k + 1)) :
    let I := Ideal.span (Set.range (parameterizedPolarRows P a b M c d))
    let N := ∏ j : Fin (k + 1), polarExponents k d j
    ∃ e : Polynomial (Polynomial K), e.Monic ∧ e.natDegree = N ∧
      (Polynomial.Bivariate.swap e).natDegree ≤
        N * (P.totalDegree * (1 + ∑ j : Fin (k + 1), (polarExponents k d j - 1))) ∧
      ∀ (t : K) (x : Fin (k + 1) → K), I ≤ RingHom.ker (eval₂Hom (Polynomial.evalRingHom t) x) →
        (e.map (Polynomial.evalRingHom t)).IsRoot (x i) := by
  intro I N
  obtain ⟨tails, htail, hcoeff, hrel, -⟩ := exists_polar_power_relations
    (parameterizedPolarLower P b M c) (parameterizedPolarLower_coeffDegreeBound P b M c)
    ha hd ((totalDegree_parameterizedPolarLower_le P b M c).trans_lt (max_lt hd hP))
  have hD : ∀ j, 0 < polarExponents k d j := by
    intro j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp [polarExponents]; omega
    · simp [polarExponents]; omega
  obtain ⟨e, hmon, hdeg, hswap, hroot⟩ := exists_powerRelationEliminant I hD tails htail
    (fun j f => hcoeff j f) hrel (X i) (V := 1) (B := 0) (totalDegree_X i).le
    (HasCoefficientDegreeBound.X i)
  refine ⟨e, hmon, hdeg, ?_, fun t x hx => by simpa using hroot t x hx⟩
  simpa using hswap

attribute [local instance] isRealClosed_real

/-- **Standard parts of polar points.** Standard parts of bounded polar points of a real polynomial, at standard values
of the first coordinate, satisfy nonzero real coordinate equations of the same degrees. -/
theorem exists_real_polar_equation {k : ℕ} (q : MvPolynomial (Fin (k + 2)) ℝ)
    {a : InfinitesimalField ℝ} (ha : a ≠ 0) (b M c : InfinitesimalField ℝ) {d : ℕ} (hd : 2 < d)
    (hq : q.totalDegree < d) (i : Fin (k + 1)) :
    let ι := infinitesimalFieldConstant ℝ
    let I := Ideal.span (Set.range (parameterizedPolarRows (MvPolynomial.map ι q) a b M c d))
    let N := ∏ j : Fin (k + 1), polarExponents k d j
    ∃ E : Polynomial (Polynomial ℝ), E ≠ 0 ∧ E.natDegree ≤ N ∧
      (Polynomial.Bivariate.swap E).natDegree ≤
        N * (q.totalDegree * (1 + ∑ j : Fin (k + 1), (polarExponents k d j - 1))) ∧
      ∀ (s : ℝ) (z : Fin (k + 1) → boundedInfinitesimalSubring ℝ),
        I ≤ RingHom.ker (eval₂Hom (Polynomial.evalRingHom (ι s)) (fun j => (z j).val)) →
        E.evalEval s (infinitesimalStandardPart hasQuadraticFactors_real (z i)) = 0 := by
  intro ι I N
  have hqι : (MvPolynomial.map ι q).totalDegree < d :=
    (Finset.sup_mono (MvPolynomial.support_map_subset ι q)).trans_lt hq
  obtain ⟨e, hmon, hdeg, hswap, hroot⟩ :=
    exists_polar_coordinate_eliminant (MvPolynomial.map ι q) ha b M c hd hqι i
  obtain ⟨E, hE0, hEdeg, hEswap, hEroot⟩ :=
    exists_nonzero_standardPart_equation hasQuadraticFactors_real e hmon.ne_zero
  refine ⟨E, hE0, hEdeg.trans hdeg.le, hEswap.trans (hswap.trans ?_), ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Finset.sup_mono
    (MvPolynomial.support_map_subset ι q)))
  intro s z hz
  have h := hroot (ι s) (fun j => (z j).val) hz
  have hval : e.evalEval (boundedInfinitesimalConstant ℝ s).val (z i).val = 0 := by
    have : (boundedInfinitesimalConstant ℝ s).val = ι s := rfl
    rw [this, Polynomial.evalEval]
    rw [Polynomial.IsRoot.def, Polynomial.eval_map] at h
    rw [← Polynomial.coe_evalRingHom, Polynomial.eval, Polynomial.hom_eval₂]
    simpa using h
  have := hEroot (boundedInfinitesimalConstant ℝ s) (z i) hval
  rwa [infinitesimalStandardPart_constant] at this

end RealAlgebraicSets.RoadmapProof
