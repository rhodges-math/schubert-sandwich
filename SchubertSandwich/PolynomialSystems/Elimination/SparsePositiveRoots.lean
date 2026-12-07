import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Multiset.Filter

/-! # Sparse polynomials have few distinct positive roots -/

namespace PolynomialSystems

open Polynomial

private theorem signVariations_lt_card_support (p : ℝ[X]) (hp : p ≠ 0) :
    p.signVariations < p.support.card := by
  by_cases he : p.eraseLead = 0
  · have hl : SignType.sign p.leadingCoeff ≠ 0 := by simp [hp]
    have hzero : SignType.sign (0 : ℝ) = 0 := by simp
    rw [signVariations_eq_eraseLead_add_ite hp, he, signVariations_zero, leadingCoeff_zero,
      hzero, neg_zero, ite_eq_right hl, add_zero, card_support_eq_one_of_eraseLead_eq_zero hp he]
    exact Nat.zero_lt_one
  · have h := signVariations_lt_card_support p.eraseLead he
    have hc := card_support_eraseLead_add_one hp
    exact (p.signVariations_le_eraseLead_succ.trans_lt (Nat.add_lt_add_right h 1)).trans_le hc.le
termination_by p.support.card
decreasing_by
  have h := card_support_eraseLead_add_one hp
  omega

/-- A finite set of distinct positive roots of a nonzero real polynomial is smaller
than its set of nonzero coefficients. -/
theorem card_positive_roots_lt_support (p : ℝ[X]) (hp : p ≠ 0) (S : Finset ℝ)
    (hS : ∀ x ∈ S, 0 < x ∧ p.IsRoot x) : S.card < p.support.card := by
  classical
  let T := p.roots.filter (0 < ·)
  have hsub : S ⊆ T.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hp).mpr
      (hS x hx).2, (hS x hx).1⟩)
  have hcard : S.card ≤ p.roots.countP (0 < ·) := by
    rw [Multiset.countP_eq_card_filter]
    exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
  exact (hcard.trans p.roots_countP_pos_le_signVariations).trans_lt
    (signVariations_lt_card_support p hp)

end PolynomialSystems
