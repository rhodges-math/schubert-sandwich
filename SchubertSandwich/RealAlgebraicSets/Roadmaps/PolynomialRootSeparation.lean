import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Tactic.Linarith
import SchubertSandwich.RealAlgebraicSets.Roadmaps.QuadraticFactors

/-! # Root separation for standard parts

An evaluation over an ordered extension cannot be infinitesimal unless
its argument is infinitesimally close to a root over the old field. The
linear factors use the distance condition and the irreducible quadratics
have a positive lower bound from completing the square.
-/

namespace RealAlgebraicSets

open Polynomial

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

/-- A monic irreducible quadratic is bounded below by a positive old-field constant. -/
theorem exists_quadratic_eval_lower_bound (f : K →+* L)
    {p : Polynomial K} (hp : p.Monic) (hirr : Irreducible p) (hdeg : p.natDegree = 2) :
    ∃ c : K, 0 < c ∧ ∀ x : L, f c ≤ p.eval₂ f x := by
  obtain ⟨a, b, hab⟩ := isMonicOfDegree_two_iff.mp ⟨hdeg, hp⟩
  let c := b - (a / 2) ^ 2
  have hc : 0 < c := by
    by_contra h
    obtain ⟨u, hu⟩ := IsSquare.of_nonneg (neg_nonneg.mpr (le_of_not_gt h))
    apply hirr.not_isRoot_of_natDegree_ne_one (by rw [hdeg]; decide) (x := u - a / 2)
    rw [IsRoot, hab]
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    dsimp [c] at hu
    linear_combination -hu
  refine ⟨c, hc, fun x => ?_⟩
  have heval : p.eval₂ f x = (x + f a / 2) ^ 2 + f c := by
    rw [hab]
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
    simp only [c, map_sub, map_div₀, map_pow, map_ofNat]
    ring
  rw [heval]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Uniform positive distance from all real roots gives a uniform positive
lower bound on the absolute value of a nonzero polynomial. -/
theorem exists_eval_bound_of_root_separation (hK : HasQuadraticFactors K)
    (f : K →+* L) (hf : StrictMono f) {p : Polynomial K} (hp : p ≠ 0)
    {d : K} (hd : 0 < d) :
    ∃ c : K, 0 < c ∧ ∀ x : L, (∀ r : K, p.IsRoot r → f d ≤ |x - f r|) →
      f c ≤ |p.eval₂ f x| := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hzero : p.natDegree = 0
    · have hcoeff : p.coeff 0 ≠ 0 := by
        simpa only [leadingCoeff, hzero] using (leadingCoeff_ne_zero.mpr hp)
      refine ⟨|p.coeff 0|, abs_pos.mpr hcoeff, fun x _ => ?_⟩
      conv_rhs => rw [eq_C_of_natDegree_eq_zero hzero, eval₂_C]
      have hmap (a : K) : f |a| = |f a| := by
        rcases le_total 0 a with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (by simpa using hf.monotone h)]
        · rw [abs_of_nonpos h, abs_of_nonpos (by simpa using hf.monotone h), map_neg]
      exact (hmap _).le
    obtain ⟨q, hq, hqi, r, hr⟩ :=
      p.exists_monic_irreducible_factor (not_isUnit_of_natDegree_pos _ (Nat.pos_of_ne_zero hzero))
    have hr₀ : r ≠ 0 := by rintro rfl; simp at hr; exact hp hr
    have hrdeg : r.natDegree < n := by
      have hsum : n = q.natDegree + r.natDegree := by
        rw [← hn, hr, natDegree_mul hqi.ne_zero hr₀]
      have hpos := hqi.natDegree_pos
      omega
    have hqdeg : q.natDegree = 1 ∨ q.natDegree = 2 := by
      have hi := hK q hqi
      have hlo := hqi.natDegree_pos
      omega
    obtain ⟨cR, hcR, hR⟩ := ih _ hrdeg hr₀ rfl
    have hQ : ∃ cQ : K, 0 < cQ ∧ ∀ x : L,
        (∀ t : K, p.IsRoot t → f d ≤ |x - f t|) → f cQ ≤ |q.eval₂ f x| := by
      rcases hqdeg with hq₁ | hq₂
      · let t := -q.coeff 0
        have hlin : q = X - C t := (hq.eq_X_add_C hq₁).trans (by simp [t])
        have hroot : p.IsRoot t := by simp [IsRoot, hr, hlin]
        refine ⟨d, hd, fun x hx => ?_⟩
        simpa [hlin] using hx t hroot
      · obtain ⟨c, hc, hbound⟩ := exists_quadratic_eval_lower_bound f hq hqi hq₂
        exact ⟨c, hc, fun x _ => (hbound x).trans (le_abs_self _)⟩
    obtain ⟨cQ, hcQ, hQbound⟩ := hQ
    refine ⟨cQ * cR, mul_pos hcQ hcR, fun x hx => ?_⟩
    have hl : f cQ ≤ |q.eval₂ f x| := hQbound x hx
    have hh : f cR ≤ |r.eval₂ f x| := hR x (fun t ht => hx t (by simp [IsRoot, hr, ht.eq_zero]))
    rw [map_mul, hr, eval₂_mul, abs_mul]
    exact mul_le_mul hl hh (by simpa using hf.monotone hcR.le) (abs_nonneg _)

/-- An infinitesimal polynomial value forces an infinitesimal distance to one
of its roots in the old field. -/
theorem exists_root_infinitesimally_close (hK : HasQuadraticFactors K) (f : K →+* L)
    (hf : StrictMono f) {p : Polynomial K} (hp : p ≠ 0) (x : L)
    (hsmall : ∀ c : K, 0 < c → |p.eval₂ f x| < f c) :
    ∃ r : K, p.IsRoot r ∧ ∀ c : K, 0 < c → |x - f r| < f c := by
  classical
  by_contra! h
  have hsep (S : Finset K) (hS : ∀ r ∈ S, p.IsRoot r) :
      ∃ d : K, 0 < d ∧ ∀ r ∈ S, f d ≤ |x - f r| := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert a S ha ih =>
      obtain ⟨d, hd, hds⟩ := ih (fun r hr => hS r (Finset.mem_insert_of_mem hr))
      obtain ⟨e, he, hea⟩ := h a (hS a (Finset.mem_insert_self _ _))
      refine ⟨min d e, lt_min hd he, ?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (hf.monotone (min_le_right _ _)).trans hea
      · exact (hf.monotone (min_le_left _ _)).trans (hds r hr)
  have hfin := finite_setOfPred_isRoot hp
  obtain ⟨d, hd, hbound⟩ := hsep hfin.toFinset (fun r hr => hfin.mem_toFinset.mp hr)
  obtain ⟨c, hc, hc'⟩ := exists_eval_bound_of_root_separation hK f hf hp hd
  exact (not_le_of_gt (hsmall c hc)) (hc' x fun r hr => hbound r (hfin.mem_toFinset.mpr hr))

end RealAlgebraicSets
