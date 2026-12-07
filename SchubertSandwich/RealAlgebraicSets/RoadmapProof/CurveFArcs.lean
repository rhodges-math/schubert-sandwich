import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveGBounds
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveDesignPolar
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.Interfaces
import SchubertSandwich.PolynomialSystems.Roadmaps.BivariateDegrees
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Arcs from closed root branches

A tuple of closed root branches on an interval gives an arc with the parameter as its first
coordinate. The remaining coordinate equations are the branch equations.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set Polynomial PolynomialSystems

/-- Weakening the degree bound of an arc. -/
def CoordinateArc.raiseDegree {k D D' : ℕ} (γ : CoordinateArc k D) (h : D ≤ D') : CoordinateArc k
  D' where
  lo := γ.lo
  hi := γ.hi
  le := γ.le
  path := γ.path
  continuousOn := γ.continuousOn
  eqn := γ.eqn
  eqn_ne := γ.eqn_ne
  eqn_degree := fun i => ⟨(γ.eqn_degree i).1.trans h, (γ.eqn_degree i).2.trans h⟩
  root := γ.root

/-- The equation `y - t` of the first coordinate of a curve parametrized by that coordinate. -/
theorem firstCoordEqn_props :
    (X - C X : Polynomial (Polynomial ℝ)) ≠ 0 ∧ (X - C X : Polynomial (Polynomial ℝ)).natDegree =
      1 ∧
      (Bivariate.swap (X - C X : Polynomial (Polynomial ℝ))).natDegree ≤ 1 ∧
      ∀ t y : ℝ, (X - C X : Polynomial (Polynomial ℝ)).evalEval t y = y - t := by
  refine ⟨X_sub_C_ne_zero _, natDegree_X_sub_C _, ?_, fun t y => ?_⟩
  · refine (natDegree_bivariate_swap_le_iff _ 1).2 fun i => ?_
    rw [coeff_sub, coeff_X, coeff_C]
    split_ifs with h1 h2 <;> first | omega | simp
  · rw [evalEval_sub, evalEval_X, evalEval_C, eval_X]

/-- The arc of a tuple of closed branches, parametrized by the first coordinate. -/
noncomputable def branchArc {k D : ℕ} {lo hi : ℝ} (h : lo ≤ hi) (g : Fin (k + 1) → ℝ → ℝ)
    (hg : ∀ i, ContinuousOn (g i) (Icc lo hi)) (F : Fin (k + 1) → Polynomial (Polynomial ℝ))
    (hF : ∀ i, F i ≠ 0)
    (hFd : ∀ i, (F i).natDegree ≤ D ∧ (Bivariate.swap (F i)).natDegree ≤ D) (hD : 1 ≤ D)
    (hroot : ∀ i, ∀ t ∈ Icc lo hi, (F i).evalEval t (g i t) = 0) : CoordinateArc (k + 2) D where
  lo := lo
  hi := hi
  le := h
  path t := WithLp.toLp 2 (Fin.cons t (fun i => g i t) : Fin (k + 2) → ℝ)
  continuousOn := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun j => ?_)
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]
      exact continuous_id.continuousOn
    · simpa only [Fin.cons_succ] using hg i
  eqn := Fin.cons (X - C X) F
  eqn_ne := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cons_zero] using firstCoordEqn_props.1
    · simpa only [Fin.cons_succ] using hF i
  eqn_degree := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]
      exact ⟨firstCoordEqn_props.2.1.le.trans hD, firstCoordEqn_props.2.2.1.trans hD⟩
    · simpa only [Fin.cons_succ] using hFd i
  root := by
    intro t ht j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero, firstCoordEqn_props.2.2.2, sub_self]
    · simpa only [Fin.cons_succ, PiLp.toLp_apply] using hroot i t ht

/-- Read the arc endpoint at zero or the corresponding interior branch value. -/
theorem branchArc_path_zero {k D : ℕ} {lo hi : ℝ} (h : lo ≤ hi) (g : Fin (k + 1) → ℝ → ℝ)
    (hg : ∀ i, ContinuousOn (g i) (Icc lo hi)) (F : Fin (k + 1) → Polynomial (Polynomial ℝ))
    (hF : ∀ i, F i ≠ 0)
    (hFd : ∀ i, (F i).natDegree ≤ D ∧ (Bivariate.swap (F i)).natDegree ≤ D) (hD : 1 ≤ D)
    (hroot : ∀ i, ∀ t ∈ Icc lo hi, (F i).evalEval t (g i t) = 0) (t : ℝ) :
    (branchArc h g hg F hF hFd hD hroot).path t 0 = t := by
  simp only [branchArc, PiLp.toLp_apply, Fin.cons_zero]

/-- A continuous map on `[lo, hi]` sending `(lo, hi)` into a closed set sends `[lo, hi]` into it. -/
theorem image_subset_of_Ioo {E : Type*} [TopologicalSpace E] {lo hi : ℝ} (h : lo < hi) {f : ℝ → E}
    (hf : ContinuousOn f (Icc lo hi)) {V : Set E} (hV : IsClosed V)
    (hin : ∀ t ∈ Ioo lo hi, f t ∈ V) : f '' Icc lo hi ⊆ V := by
  have hS : IsClosed (Icc lo hi ∩ f ⁻¹' V) := hf.preimage_isClosed_of_isClosed isClosed_Icc hV
  have hsub : Ioo lo hi ⊆ Icc lo hi ∩ f ⁻¹' V := fun t ht => ⟨Ioo_subset_Icc_self ht, hin t ht⟩
  have hcl := hS.closure_subset_iff.2 hsub
  rw [closure_Ioo h.ne] at hcl
  rintro _ ⟨t, ht, rfl⟩
  exact (hcl ht).2

/-- Real algebraic sets are closed. -/
theorem isClosed_algebraicZeroSet' {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsClosed (algebraicZeroSet p) :=
  isClosed_eq ((MvPolynomial.continuous_eval p).comp (PiLp.continuous_ofLp 2 _)) continuous_const

/-- Multiplying a coordinate equation by the value variable makes its value degree positive,
keeps its
parameter degree and keeps its roots. -/
theorem mulX_props (E : Polynomial (Polynomial ℝ)) (hE : E ≠ 0) :
    E * X ≠ 0 ∧ (E * X).natDegree = E.natDegree + 1 ∧
      (∀ S, (Bivariate.swap E).natDegree ≤ S → (Bivariate.swap (E * X)).natDegree ≤ S) ∧
      ∀ t y, E.evalEval t y = 0 → (E * X).evalEval t y = 0 := by
  refine ⟨mul_ne_zero hE X_ne_zero, natDegree_mul_X hE, fun S hS => ?_, fun t y h => ?_⟩
  · rw [natDegree_bivariate_swap_le_iff] at hS ⊢
    intro i
    cases i with
    | zero => simp
    | succ n => rw [coeff_mul_X]; exact hS n
  · rw [evalEval_mul, h, zero_mul]

/-- Each exponent of the polar system is at most the chosen exponent. -/
theorem polarExponents_le (k e : ℕ) (j : Fin (k + 1)) : polarExponents k e j ≤ e := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [polarExponents]
  · simp only [polarExponents, Fin.cons_succ]
    omega

/-- The degree bounds of the coordinate equations of Part A, in terms of a degree bound `d`. -/
theorem polar_bounds (k d : ℕ) (p : MvPolynomial (Fin (k + 2)) ℝ) (hp : p.totalDegree ≤ d) :
    ∏ j : Fin (k + 1), polarExponents k (2 * p.totalDegree + 4) j ≤ (2 * d + 4) ^ (k + 1) ∧
      (∏ j : Fin (k + 1), polarExponents k (2 * p.totalDegree + 4) j) *
          ((p ^ 2).totalDegree *
            (1 + ∑ j : Fin (k + 1), (polarExponents k (2 * p.totalDegree + 4) j - 1))) ≤
        (2 * d + 4) ^ (k + 1) * (2 * d * (1 + (k + 1) * (2 * d + 4))) := by
  have he : 2 * p.totalDegree + 4 ≤ 2 * d + 4 := by omega
  have hprod : ∏ j : Fin (k + 1), polarExponents k (2 * p.totalDegree + 4) j ≤ (2 * d + 4) ^ (k +
    1) := by
    refine (Finset.prod_le_pow_card _ _ _ fun j _ => (polarExponents_le k _ j).trans he).trans ?_
    simp
  have hsum : ∑ j : Fin (k + 1), (polarExponents k (2 * p.totalDegree + 4) j - 1) ≤
      (k + 1) * (2 * d + 4) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ =>
      (Nat.sub_le _ _).trans ((polarExponents_le k _ j).trans he)).trans ?_
    simp
  have hp2 : (p ^ 2).totalDegree ≤ 2 * d := (MvPolynomial.totalDegree_pow p 2).trans (by omega)
  exact ⟨hprod, Nat.mul_le_mul hprod (Nat.mul_le_mul hp2 (by omega))⟩

/-- The curve equation bound dominates the eliminant factor bound. -/
theorem curveEqnBound_ge_left (k d N : ℕ) (h : N ≤ (2 * d + 4) ^ (k + 1)) :
    N + 1 ≤ curveEqnBound k d := by
  unfold curveEqnBound
  omega

/-- The curve equation bound dominates the substituted degree bound. -/
theorem curveEqnBound_ge_right (k d S : ℕ)
    (h : S ≤ (2 * d + 4) ^ (k + 1) * (2 * d * (1 + (k + 1) * (2 * d + 4)))) :
    S ≤ curveEqnBound k d := by
  unfold curveEqnBound
  omega

/-- The equation degree bound is positive. -/
theorem one_le_curveEqnBound (k d : ℕ) : 1 ≤ curveEqnBound k d := by
  unfold curveEqnBound
  omega

end RealAlgebraicSets.RoadmapProof
