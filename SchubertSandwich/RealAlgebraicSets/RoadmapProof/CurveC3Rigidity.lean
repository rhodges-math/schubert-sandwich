import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveC1Eliminant
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveDesignBranches
import SchubertSandwich.RealAlgebraicSets.AlgebraicZeroSets
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Membership rigidity between exceptional heights

Split the largest power of the value variable from the eliminant. Between zeros of the remaining
constant coefficient, a continuous curve satisfying the coordinate equations either stays in the
specified zero set or stays outside it.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set PolynomialSystems

/-- **Power splitting.** Splitting off the largest power of the value variable. The constant coefficient of
the cofactor is a nonzero polynomial in the parameter of degree at most `(swap R).natDegree`. -/
theorem exists_trailing_split (R : Polynomial (Polynomial ℝ)) (hR : R ≠ 0) :
    ∃ (m : ℕ) (R' : Polynomial (Polynomial ℝ)), R = Polynomial.X ^ m * R' ∧ R'.coeff 0 ≠ 0 ∧
      (R'.coeff 0).natDegree ≤ (Polynomial.Bivariate.swap R).natDegree := by
  obtain ⟨q, hq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hR 0
  rw [map_zero, sub_zero] at hq hndvd
  generalize R.rootMultiplicity 0 = m at hq
  refine ⟨m, q, hq, fun h => hndvd (Polynomial.X_dvd_iff.2 h), ?_⟩
  have hcoef : R.coeff m = q.coeff 0 := by
    rw [hq]
    simp [Polynomial.coeff_X_pow_mul']
  rw [← hcoef]
  exact (natDegree_bivariate_swap_le_iff R _).1 le_rfl m

/-- The real zeros of a polynomial form a finite set of size at most its degree. -/
theorem card_roots_toFinset_le (f : Polynomial ℝ) : f.roots.toFinset.card ≤ f.natDegree :=
  (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)

/-- **Membership rigidity.** For coordinate equations `Eᵢ` of positive degree in the
value, there is a finite set `Z` of parameters, of size at most `elimBound k d D`, such that on
every
preconnected set of parameters avoiding `Z`, a continuous curve `t ↦ (t, y t)` whose free
coordinates
satisfy `Eᵢ(t, y t i) = 0` lies entirely in the zero set of `p` or entirely outside it. -/
theorem exists_membership_rigidity {k d D : ℕ} (p : MvPolynomial (Fin (k + 2)) ℝ)
    (E : Fin (k + 1) → Polynomial (Polynomial ℝ)) (hE : ∀ i, 0 < (E i).natDegree)
    (hEd : ∀ i, (E i).natDegree ≤ D ∧ (Polynomial.Bivariate.swap (E i)).natDegree ≤ D)
    (hp : p.totalDegree ≤ d) :
    ∃ Z : Finset ℝ, Z.card ≤ elimBound k d D ∧
      ∀ {J : Set ℝ}, IsPreconnected J → Disjoint J (Z : Set ℝ) →
      ∀ y : ℝ → Fin (k + 1) → ℝ, ContinuousOn y J →
        (∀ t ∈ J, ∀ i, (E i).evalEval t (y t i) = 0) →
        (∀ t ∈ J, MvPolynomial.eval (Fin.cons t (y t) : Fin (k + 2) → ℝ) p = 0) ∨
          (∀ t ∈ J, MvPolynomial.eval (Fin.cons t (y t) : Fin (k + 2) → ℝ) p ≠ 0) := by
  classical
  obtain ⟨R, hR0, -, hRswap, hRroot⟩ := exists_membership_eliminant p E hE hEd hp
  obtain ⟨m, R', hsplit, hc0, hcdeg⟩ := exists_trailing_split R hR0
  refine ⟨(R'.coeff 0).roots.toFinset,
    (card_roots_toFinset_le _).trans (hcdeg.trans hRswap), ?_⟩
  intro J hJ hdisj y hy hyE
  have hg : ContinuousOn (fun t => (Fin.cons t (y t) : Fin (k + 2) → ℝ)) J := by
    refine continuousOn_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]
      exact continuousOn_id
    · simp only [Fin.cons_succ]
      exact (continuous_apply i).comp_continuousOn hy
  refine eq_zero_or_ne_zero_of_eliminant hJ
    ((MvPolynomial.continuous_eval p).comp_continuousOn hg) R' m ?_ ?_
  · intro t ht
    rw [← hsplit]
    exact hRroot t (y t) (hyE t ht)
  · intro t ht h0
    have hmem : t ∈ ((R'.coeff 0).roots.toFinset : Set ℝ) := by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hc0]
      exact h0
    exact Set.disjoint_left.1 hdisj ht hmem

/-- Membership rigidity stated with the zero set in Euclidean coordinates. -/
theorem exists_membership_rigidity_zeroSet {k d D : ℕ} (p : MvPolynomial (Fin (k + 2)) ℝ)
    (E : Fin (k + 1) → Polynomial (Polynomial ℝ)) (hE : ∀ i, 0 < (E i).natDegree)
    (hEd : ∀ i, (E i).natDegree ≤ D ∧ (Polynomial.Bivariate.swap (E i)).natDegree ≤ D)
    (hp : p.totalDegree ≤ d) :
    ∃ Z : Finset ℝ, Z.card ≤ elimBound k d D ∧
      ∀ {J : Set ℝ}, IsPreconnected J → Disjoint J (Z : Set ℝ) →
      ∀ y : ℝ → Fin (k + 1) → ℝ, ContinuousOn y J →
        (∀ t ∈ J, ∀ i, (E i).evalEval t (y t i) = 0) →
        (∀ t ∈ J, WithLp.toLp 2 (Fin.cons t (y t) : Fin (k + 2) → ℝ) ∈ algebraicZeroSet p) ∨
          (∀ t ∈ J, WithLp.toLp 2 (Fin.cons t (y t) : Fin (k + 2) → ℝ) ∉ algebraicZeroSet p) := by
  obtain ⟨Z, hZ, hrig⟩ := exists_membership_rigidity p E hE hEd hp
  refine ⟨Z, hZ, fun hJ hdisj y hy hyE => ?_⟩
  simpa only [algebraicZeroSet, Set.mem_ofPred_eq, WithLp.ofLp_toLp] using
    hrig hJ hdisj y hy hyE

end RealAlgebraicSets.RoadmapProof
