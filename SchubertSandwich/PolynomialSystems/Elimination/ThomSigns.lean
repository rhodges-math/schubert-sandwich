import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Order.Interval.Set.Infinite

/-! # Thom signs of real polynomial roots

Agreement of the signs of successive derivatives at two points forces
the signs to agree throughout the interval between them. In particular,
the signs of the derivatives distinguish the real roots.
-/

namespace RealAlgebraicSets

open Function Polynomial Set

/-- Two reals have the same sign, with zero distinguished. -/
def SameSign (x y : ℝ) : Prop := (0 ≤ x ↔ 0 ≤ y) ∧ (x ≤ 0 ↔ y ≤ 0)

private theorem sameSign_symm {x y : ℝ} (h : SameSign x y) : SameSign y x :=
  ⟨h.1.symm, h.2.symm⟩

private theorem sameSign_of_between {x y z : ℝ} (h : SameSign x y)
    (hx : x ≤ z) (hy : z ≤ y) : SameSign x z :=
  ⟨⟨fun hz => hz.trans hx, fun hz => h.1.mpr (hz.trans hy)⟩,
    ⟨fun hz => hy.trans (h.2.mp hz), fun hz => hx.trans hz⟩⟩

private theorem sameSign_of_between_reversed {x y z : ℝ} (h : SameSign x y)
    (hx : z ≤ x) (hy : y ≤ z) : SameSign x z :=
  ⟨⟨fun hz => (h.1.mp hz).trans hy, fun hz => hz.trans hx⟩,
    ⟨fun hz => hx.trans hz, fun hz => h.2.mpr (hy.trans hz)⟩⟩

/-- Agreement of all derivative signs at the endpoints of an interval
implies agreement of the polynomial sign on the interval. -/
theorem sameSign_eval_of_same_derivative_signs (p : Polynomial ℝ) {a b : ℝ}
    (hab : a ≤ b) (hsign : ∀ j : ℕ, SameSign ((derivative^[j] p).eval a)
      ((derivative^[j] p).eval b)) {t : ℝ} (ht : t ∈ Icc a b) :
    SameSign (p.eval a) (p.eval t) := by
  by_cases hp : p.natDegree = 0
  · have hpC : ∃ c, p = C c := ⟨p.coeff 0, eq_C_of_natDegree_eq_zero hp⟩
    obtain ⟨c, rfl⟩ := hpC
    simp [SameSign]
  have hp' (x : ℝ) (hx : x ∈ Icc a b) :
      SameSign (p.derivative.eval a) (p.derivative.eval x) := by
    apply sameSign_eval_of_same_derivative_signs p.derivative hab _ hx
    intro j
    simpa only [Function.iterate_succ_apply] using hsign (j + 1)
  have hs₀ : SameSign (p.eval a) (p.eval b) := hsign 0
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  by_cases hpos : 0 ≤ p.derivative.eval a
  · have hm : MonotoneOn p.eval (Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b) p.differentiable.continuous.continuousOn
        p.differentiableOn
        (fun x hx => by rw [p.deriv]; exact (hp' x (interior_subset hx)).1.mp hpos)
    exact sameSign_of_between hs₀ (hm ha ht ht.1) (hm ht hb ht.2)
  · have hm : AntitoneOn p.eval (Icc a b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a b) p.differentiable.continuous.continuousOn
        p.differentiableOn
        (fun x hx => by rw [p.deriv]; exact (hp' x (interior_subset hx)).2.mp (le_of_not_ge hpos))
    exact sameSign_of_between_reversed hs₀ (hm ha ht ht.1) (hm ht hb ht.2)
termination_by p.natDegree
decreasing_by exact Polynomial.natDegree_derivative_lt hp

/-- A real root of a nonzero polynomial is unique among roots with the
same Thom encoding, using derivatives up to the degree of the polynomial. -/
theorem eq_of_roots_with_same_thom_signs (p : Polynomial ℝ) (hp : p ≠ 0) {a b : ℝ}
    (ha : p.eval a = 0) (hb : p.eval b = 0)
    (hsign : ∀ j : Fin (p.natDegree + 1),
      SameSign ((derivative^[j.val] p).eval a) ((derivative^[j.val] p).eval b)) :
    a = b := by
  classical
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (fun j => sameSign_symm (hsign j)) (le_of_not_ge hab)).symm
  by_contra! hne
  have hlt := hab.lt_of_ne hne
  have hsub : Ioo a b ⊆ ↑p.roots.toFinset := by
    intro t ht
    have hs := sameSign_eval_of_same_derivative_signs p hab
      (fun j => by
        by_cases hj : j ≤ p.natDegree
        · exact hsign ⟨j, Nat.lt_succ_of_le hj⟩
        · simp [SameSign, iterate_derivative_eq_zero (lt_of_not_ge hj)])
      (Ioo_subset_Icc_self ht)
    rw [ha] at hs
    change t ∈ p.roots.toFinset
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact le_antisymm (hs.2.mp le_rfl) (hs.1.mp le_rfl)
  exact (Ioo_infinite hlt) (p.roots.toFinset.finite_toSet.subset hsub)

end RealAlgebraicSets
