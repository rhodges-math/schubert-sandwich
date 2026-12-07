import SchubertSandwich.PolynomialSystems.Roadmaps.ParametricPowerElimination
import SchubertSandwich.PolynomialSystems.Elimination.CoefficientDegrees
import SchubertSandwich.PolynomialSystems.Roadmaps.BivariateDegrees
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.Basic.Real.Basic

/-! # A polynomial for values along coordinate equations

Scale each free coordinate by the leading coefficient of its equation to obtain monic relations.
An eliminant for the scaled polynomial value gives a nonzero bivariate equation for the original
value, with degree bounds uniform in the first coordinate.
-/

namespace RealAlgebraicSets.RoadmapProof

open Finset PolynomialSystems

/-- The degree bound in the parameter of the membership eliminant. -/
def elimBound (k d D : ℕ) : ℕ :=
  D ^ (k + 1) * ((d + (k + 1) * (d * D)) + (D + D * D) * (d + (k + 1) * D)) +
    D ^ (k + 1) * ((k + 1) * (d * D))

/-- Bivariate evaluation as an evaluation along `evalRingHom`. -/
theorem evalEval_eq_eval₂ (t y : ℝ) (P : Polynomial (Polynomial ℝ)) :
    P.evalEval t y = P.eval₂ (Polynomial.evalRingHom t) y := by
  rw [Polynomial.evalEval, ← Polynomial.coe_evalRingHom, Polynomial.eval, Polynomial.hom_eval₂]
  simp

/-- The terms below the leading one of a univariate polynomial, written in the variable `i`. -/
noncomputable def monicTail {k : ℕ} (e : Polynomial (Polynomial ℝ)) (n : ℕ) (i : Fin (k + 1)) :
    MvPolynomial (Fin (k + 1)) (Polynomial ℝ) :=
  ∑ j ∈ range n, MvPolynomial.C (e.coeff j) * MvPolynomial.X i ^ j

/-- Evaluate the lower coefficients of the eliminant after a coordinate change. -/
theorem eval₂Hom_monicTail {k : ℕ} (e : Polynomial (Polynomial ℝ)) (he : e.Monic)
    (i : Fin (k + 1)) (t : ℝ) (u : Fin (k + 1) → ℝ) :
    MvPolynomial.eval₂Hom (Polynomial.evalRingHom t) u
        (MvPolynomial.X i ^ e.natDegree + monicTail e e.natDegree i) =
      e.eval₂ (Polynomial.evalRingHom t) (u i) := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, he.coeff_natDegree, monicTail]
  simp only [map_add, map_pow, map_sum, map_mul, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, map_one, one_mul]
  rw [add_comm]

/-- Removing the leading term gives total degree below the monic order. -/
theorem totalDegree_monicTail_lt {k : ℕ} (e : Polynomial (Polynomial ℝ)) {n : ℕ} (hn : 0 < n)
    (i : Fin (k + 1)) : (monicTail e n i).totalDegree < n := by
  refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum_le (d := n - 1) ?_) (by omega)
  intro j hj
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]
  have := Finset.mem_range.1 hj
  omega

/-- The monic tail inherits the coefficient degree bound. -/
theorem hasCoefficientDegreeBound_monicTail {k : ℕ} (e : Polynomial (Polynomial ℝ)) (n L : ℕ)
    (he : ∀ j < n, (e.coeff j).natDegree ≤ L) (i : Fin (k + 1)) :
    HasCoefficientDegreeBound (monicTail e n i) L := by
  refine HasCoefficientDegreeBound.sum _ _ fun j hj => ?_
  have h := (HasCoefficientDegreeBound.C (σ := Fin (k + 1)) (e.coeff j)
    (he j (Finset.mem_range.1 hj))).mul ((HasCoefficientDegreeBound.X i).pow j)
  exact h.mono (by simp)

/-- `p(t, u / lc)` with its denominators cleared by `∏ lcᵢ ^ d`, computed monomialwise. -/
noncomputable def clearedValue {k : ℕ} (p : MvPolynomial (Fin (k + 2)) ℝ)
    (lc : Fin (k + 1) → Polynomial ℝ) (d : ℕ) : MvPolynomial (Fin (k + 1)) (Polynomial ℝ) :=
  ∑ m ∈ p.support, MvPolynomial.C (Polynomial.C (p.coeff m) * Polynomial.X ^ (m 0) *
    ∏ i, lc i ^ (d - m i.succ)) * ∏ i, MvPolynomial.X i ^ (m i.succ)

/-- The total degree bounds the exponent sum of each supported monomial. -/
theorem support_degree_le {k d : ℕ} {p : MvPolynomial (Fin (k + 2)) ℝ} (hp : p.totalDegree ≤ d)
    {m : Fin (k + 2) →₀ ℕ} (hm : m ∈ p.support) : m 0 + ∑ i : Fin (k + 1), m i.succ ≤ d := by
  have h := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ] at h
  exact h.trans hp

/-- The cleared equation evaluates to the scaled original equation. -/
theorem eval₂Hom_clearedValue {k d : ℕ} (p : MvPolynomial (Fin (k + 2)) ℝ) (hp : p.totalDegree ≤ d)
    (lc : Fin (k + 1) → Polynomial ℝ) (t : ℝ) (y : Fin (k + 1) → ℝ) :
    MvPolynomial.eval₂Hom (Polynomial.evalRingHom t) (fun i => (lc i).eval t * y i)
        (clearedValue p lc d) =
      (∏ i, (lc i).eval t ^ d) * MvPolynomial.eval (Fin.cons t y : Fin (k + 2) → ℝ) p := by
  rw [MvPolynomial.eval_eq', Finset.mul_sum, clearedValue, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : ∀ i : Fin (k + 1), m i.succ ≤ d := fun i =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      ((Nat.le_add_left _ _).trans (support_degree_le hp hm))
  have key : (∏ i, (lc i).eval t ^ (d - m i.succ)) * ∏ i, (lc i).eval t ^ (m i.succ) =
      ∏ i, (lc i).eval t ^ d := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, Nat.sub_add_cancel (hle i)]
  rw [Fin.prod_univ_succ (n := k + 1)]
  simp only [map_mul, map_prod, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, Fin.cons_zero, Fin.cons_succ,
    mul_pow, Finset.prod_mul_distrib]
  linear_combination (p.coeff m * t ^ (m 0) * ∏ i, y i ^ (m i.succ)) * key

/-- The original degree bounds the degree in the cleared variables. -/
theorem totalDegree_clearedValue_le {k d : ℕ} (p : MvPolynomial (Fin (k + 2)) ℝ)
    (hp : p.totalDegree ≤ d) (lc : Fin (k + 1) → Polynomial ℝ) :
    (clearedValue p lc d).totalDegree ≤ d := by
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp only [MvPolynomial.totalDegree_X_pow]
  exact (Nat.le_add_left _ _).trans (support_degree_le hp hm)

/-- Bound the remaining univariate coefficient degrees after clearing. -/
theorem hasCoefficientDegreeBound_clearedValue {k d D : ℕ} (p : MvPolynomial (Fin (k + 2)) ℝ)
    (hp : p.totalDegree ≤ d) (lc : Fin (k + 1) → Polynomial ℝ) (hlc : ∀ i, (lc i).natDegree ≤ D) :
    HasCoefficientDegreeBound (clearedValue p lc d) (d + (k + 1) * (d * D)) := by
  refine HasCoefficientDegreeBound.sum _ _ fun m hm => ?_
  have hc : (Polynomial.C (p.coeff m) * Polynomial.X ^ (m 0) *
      ∏ i, lc i ^ (d - m i.succ)).natDegree ≤ d + (k + 1) * (d * D) := by
    refine Polynomial.natDegree_mul_le.trans (add_le_add ?_ ?_)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _ |>.trans ?_)
      have := support_degree_le hp hm
      omega
    · refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have : ∀ i ∈ (univ : Finset (Fin (k + 1))), (lc i ^ (d - m i.succ)).natDegree ≤ d * D :=
        fun i _ => Polynomial.natDegree_pow_le.trans
          (Nat.mul_le_mul (Nat.sub_le _ _) (hlc i))
      refine (Finset.sum_le_sum this).trans ?_
      simp
  have h := (HasCoefficientDegreeBound.C (σ := Fin (k + 1)) _ hc).mul
    (HasCoefficientDegreeBound.prod univ (fun i => MvPolynomial.X i ^ (m i.succ))
      (fun i => 0 * m i.succ) fun i _ => (HasCoefficientDegreeBound.X i).pow _)
  exact h.mono (by simp)

/-- **Eliminant lemma.** Along points whose free coordinates satisfy the coordinate equations `Eᵢ`, the
values of `p` are roots of one nonzero bivariate polynomial `R`, with degree `≤ D ^ (k+1)` in the
value and `≤ elimBound k d D` in the parameter. No condition on the leading coefficients is
needed. -/
theorem exists_membership_eliminant {k d D : ℕ} (p : MvPolynomial (Fin (k + 2)) ℝ)
    (E : Fin (k + 1) → Polynomial (Polynomial ℝ)) (hE : ∀ i, 0 < (E i).natDegree)
    (hEd : ∀ i, (E i).natDegree ≤ D ∧ (Polynomial.Bivariate.swap (E i)).natDegree ≤ D)
    (hp : p.totalDegree ≤ d) :
    ∃ R : Polynomial (Polynomial ℝ), R ≠ 0 ∧ R.natDegree ≤ D ^ (k + 1) ∧
      (Polynomial.Bivariate.swap R).natDegree ≤ elimBound k d D ∧
      ∀ (t : ℝ) (y : Fin (k + 1) → ℝ), (∀ i, (E i).evalEval t (y i) = 0) →
        R.evalEval t (MvPolynomial.eval (Fin.cons t y : Fin (k + 2) → ℝ) p) = 0 := by
  classical
  let n : Fin (k + 1) → ℕ := fun i => (E i).natDegree
  let lc : Fin (k + 1) → Polynomial ℝ := fun i => (E i).leadingCoeff
  let e : Fin (k + 1) → Polynomial (Polynomial ℝ) := fun i => (E i).integralNormalization
  have hE0 : ∀ i, E i ≠ 0 := fun i h => by
    have := hE i
    rw [h, Polynomial.natDegree_zero] at this
    exact lt_irrefl _ this
  have hemon : ∀ i, (e i).Monic := fun i => Polynomial.monic_integralNormalization (hE0 i)
  have hen : ∀ i, (e i).natDegree = n i := fun i => Polynomial.natDegree_integralNormalization
  have hcoefE : ∀ i j, ((E i).coeff j).natDegree ≤ D := fun i =>
    (natDegree_bivariate_swap_le_iff _ _).1 (hEd i).2
  have hlc : ∀ i, (lc i).natDegree ≤ D := fun i => hcoefE i _
  have hecoef : ∀ i, ∀ j < n i, ((e i).coeff j).natDegree ≤ D + D * D := by
    intro i j hj
    simp only [e]
    rw [Polynomial.integralNormalization_coeff_ne_natDegree (ne_of_lt hj)]
    refine Polynomial.natDegree_mul_le.trans (add_le_add (hcoefE i j) ?_)
    refine Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul ?_ (hlc i))
    have := (hEd i).1
    simp only [n] at hj
    omega
  let tails : Fin (k + 1) → MvPolynomial (Fin (k + 1)) (Polynomial ℝ) :=
    fun i => monicTail (e i) (n i) i
  let rel : Fin (k + 1) → MvPolynomial (Fin (k + 1)) (Polynomial ℝ) :=
    fun i => MvPolynomial.X i ^ n i + tails i
  let I : Ideal (MvPolynomial (Fin (k + 1)) (Polynomial ℝ)) := Ideal.span (Set.range rel)
  let value := clearedValue p lc d
  obtain ⟨P, hPmon, hPdeg, hPswap, hProot⟩ := exists_powerRelationEliminant (K := ℝ) I
    (D := n) (L := D + D * D) (B := d + (k + 1) * (d * D)) (V := d) hE tails
    (fun i => totalDegree_monicTail_lt (e i) (hE i) i)
    (fun i => hasCoefficientDegreeBound_monicTail (e i) (n i) _ (hecoef i) i)
    (fun i => Ideal.subset_span ⟨i, rfl⟩) value (totalDegree_clearedValue_le p hp lc)
    (hasCoefficientDegreeBound_clearedValue p hp lc hlc)
  let c : Polynomial ℝ := ∏ i, lc i ^ d
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.2 (hE0 i))
  have hN : ∏ i, n i ≤ D ^ (k + 1) := by
    calc ∏ i, n i ≤ ∏ _i : Fin (k + 1), D :=
          Finset.prod_le_prod fun i _ => (hEd i).1
      _ = D ^ (k + 1) := by simp
  have hc : c.natDegree ≤ (k + 1) * (d * D) := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i, (lc i ^ d).natDegree ≤ ∑ _i : Fin (k + 1), d * D :=
          Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
            (hlc i))
      _ = (k + 1) * (d * D) := by simp
  have hsum : ∑ i, (n i - 1) ≤ (k + 1) * D := by
    calc ∑ i, (n i - 1) ≤ ∑ _i : Fin (k + 1), D :=
          Finset.sum_le_sum fun i _ => (Nat.sub_le _ _).trans (hEd i).1
      _ = (k + 1) * D := by simp
  refine ⟨P.comp (Polynomial.C c * Polynomial.X), ?_, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg (fun q => Polynomial.coeff q P.natDegree) h
    simp only [Polynomial.comp_C_mul_X_coeff, hPmon.coeff_natDegree, one_mul,
      Polynomial.coeff_zero] at h'
    exact pow_ne_zero _ hc0 h'
  · refine Polynomial.natDegree_comp_le.trans ?_
    have h1 : (Polynomial.C c * Polynomial.X : Polynomial (Polynomial ℝ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    calc P.natDegree * (Polynomial.C c * Polynomial.X).natDegree ≤ P.natDegree * 1 :=
          Nat.mul_le_mul_left _ h1
      _ ≤ D ^ (k + 1) := by rw [mul_one, hPdeg]; exact hN
  · refine (natDegree_bivariate_swap_le_iff _ _).2 fun j => ?_
    rw [Polynomial.comp_C_mul_X_coeff]
    by_cases hj : j ≤ P.natDegree
    · refine Polynomial.natDegree_mul_le.trans ?_
      have hPj := (natDegree_bivariate_swap_le_iff P _).1 le_rfl j
      have h1 : (P.coeff j).natDegree ≤
          D ^ (k + 1) * ((d + (k + 1) * (d * D)) + (D + D * D) * (d + (k + 1) * D)) := by
        refine hPj.trans (hPswap.trans ?_)
        exact Nat.mul_le_mul hN (add_le_add le_rfl
          (Nat.mul_le_mul_left _ (add_le_add le_rfl hsum)))
      have h2 : (c ^ j).natDegree ≤ D ^ (k + 1) * ((k + 1) * (d * D)) := by
        refine Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul ?_ hc)
        rw [hPdeg] at hj
        exact hj.trans hN
      exact add_le_add h1 h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hj), zero_mul,
        Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · intro t y hy
    let f := Polynomial.evalRingHom t
    let u : Fin (k + 1) → ℝ := fun i => (lc i).eval t * y i
    have hI : I ≤ RingHom.ker (MvPolynomial.eval₂Hom f u) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      have h := eval₂Hom_monicTail (e i) (hemon i) i t u
      rw [hen i] at h
      change MvPolynomial.eval₂Hom f u (MvPolynomial.X i ^ n i + monicTail (e i) (n i) i) = 0
      rw [h]
      have hu : u i = f (lc i) * y i := rfl
      rw [hu, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (hE i) f (y i),
        ← evalEval_eq_eval₂, hy i, mul_zero]
    have hroot := hProot t u hI
    have hval : MvPolynomial.eval₂Hom (Polynomial.evalRingHom t) u value =
        c.eval t * MvPolynomial.eval (Fin.cons t y : Fin (k + 2) → ℝ) p := by
      rw [eval₂Hom_clearedValue p hp lc t y]
      simp [c, Polynomial.eval_prod]
    rw [hval, Polynomial.IsRoot.def, Polynomial.eval_map] at hroot
    rw [evalEval_eq_eval₂, Polynomial.eval₂_comp]
    simpa using hroot

end RealAlgebraicSets.RoadmapProof
