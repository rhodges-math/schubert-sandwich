
import SchubertSandwich.PolynomialSystems.Elimination.SturmChain
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # Clearance of the sign-based move of a splitting point -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

private theorem exists_root_Icc_of_eval_mul_nonpos (p : ℝ[X]) {a b : ℝ}
    (hab : a ≤ b) (h : p.eval a * p.eval b ≤ 0) :
    ∃ r ∈ Set.Icc a b, p.eval r = 0 := by
  rcases mul_nonpos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Icc' hab p.continuousOn ⟨hb, ha⟩
  · exact intermediate_value_Icc hab p.continuousOn ⟨ha, hb⟩

private theorem eval_mul_nonpos_of_unique_root {p : ℝ[X]} (hp : IsCoprime p p.derivative)
    {a b r : ℝ} (hr : p.eval r = 0) (hpos : r ∈ Set.Icc a b)
    (hunique : ∀ x ∈ Set.Icc a b, p.eval x = 0 → x = r) :
    p.eval a * p.eval b ≤ 0 := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr
  have hf (t : ℝ) : p.eval t = (t - r) * q.eval t := by rw [hq]; simp
  have hqroot : q.eval r = p.derivative.eval r := by rw [hq, derivative_mul]; simp
  have hn : q.eval r ≠ 0 := hqroot ▸
    (coprime_eval_disjoint hp r).resolve_left (fun h => h hr)
  have hnoothers (x : ℝ) (hx : x ∈ Set.Icc a b) : q.eval x ≠ 0 := by
    intro h
    have hp0 : p.eval x = 0 := by simp [hf, h]
    exact hn (hunique x hx hp0 ▸ h)
  have hprod : 0 ≤ q.eval a * q.eval b := by
    by_contra! hh
    obtain ⟨x, hx, hzero⟩ := exists_root_Icc_of_eval_mul_nonpos q (hpos.1.trans hpos.2) hh.le
    exact hnoothers x hx hzero
  rw [hf a, hf b, mul_mul_mul_comm]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpos.1) (sub_nonneg.mpr hpos.2)) hprod

/-- The local move away from a simple root detected by one of the two sign tests. -/
noncomputable def moveSplittingPoint (p : ℝ[X]) (x clearance : ℝ) : ℝ :=
  if p.eval x = 0 then x - 2 * clearance
  else if p.eval x * p.eval (x + clearance) ≤ 0 then x - clearance
  else if p.eval x * p.eval (x - clearance) ≤ 0 then x + clearance
  else x

/-- The clearance move shifts the point by at most one rounding cell. -/
theorem moveSplittingPoint_displacement_le (p : ℝ[X]) (x clearance : ℝ)
    (hclearance : 0 ≤ clearance) :
    |moveSplittingPoint p x clearance - x| ≤ 2 * clearance := by
  unfold moveSplittingPoint
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private theorem clearance_of_separation {p : ℝ[X]} {point root anchor δ : ℝ}
    (hsep : ∀ r s, p.eval r = 0 → p.eval s = 0 → r ≠ s → 3 * δ < |r - s|)
    (ha : p.eval anchor = 0) (hr : p.eval root = 0) (hneq : anchor ≠ root)
    (hclose : |point - anchor| ≤ 2 * δ) : δ < |point - root| := by
  have ht := abs_add_le (anchor - point) (point - root)
  rw [sub_add_sub_cancel, abs_sub_comm anchor point] at ht
  linarith [hsep anchor root ha hr hneq]

/-- For a real simple-root polynomial with a sufficiently fine grid, the sign-based
move leaves every real root strictly outside the requested clearance interval. -/
theorem moveSplittingPoint_clears_realRoots {p : ℝ[X]} (hp : IsCoprime p p.derivative)
    {x δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, p.eval r = 0 → p.eval s = 0 → r ≠ s → 3 * δ < |r - s|)
    {root : ℝ} (hroot : p.eval root = 0) :
    δ < |moveSplittingPoint p x δ - root| := by
  unfold moveSplittingPoint
  split_ifs with hx hpR hpL
  · by_cases h : root = x
    · subst root
      rw [abs_sub_comm]
      linarith [le_abs_self (x - (x - 2 * δ))]
    · exact clearance_of_separation hsep hx hroot (Ne.symm h) (by rw [abs_le]; constructor
      <;> linarith)
  · obtain ⟨anchor, hA, ha⟩ := exists_root_Icc_of_eval_mul_nonpos p (by linarith : x ≤ x + δ) hpR
    have hax : x < anchor := hA.1.lt_of_ne (fun h => hx (h.symm ▸ ha))
    by_cases he : root = anchor
    · subst root
      rw [abs_sub_comm]
      linarith [le_abs_self (anchor - (x - δ))]
    · exact clearance_of_separation hsep ha hroot (Ne.symm he)
        (by rw [abs_le]; constructor <;> linarith [hA.1, hA.2])
  · have hpL' : p.eval (x - δ) * p.eval x ≤ 0 := by simpa only [mul_comm] using hpL
    obtain ⟨anchor, hA, ha⟩ := exists_root_Icc_of_eval_mul_nonpos p (by linarith : x - δ ≤ x) hpL'
    have hax : anchor < x := hA.2.lt_of_ne (fun h => hx (h ▸ ha))
    by_cases he : root = anchor
    · subst root
      linarith [le_abs_self (x + δ - anchor)]
    · exact clearance_of_separation hsep ha hroot (Ne.symm he)
        (by rw [abs_le]; constructor <;> linarith [hA.1, hA.2])
  · by_contra! hclose
    obtain ⟨hl, hr⟩ := abs_le.mp hclose
    have hlow : x - δ ≤ root := by linarith
    have hhigh : root ≤ x + δ := by linarith
    by_cases hlo : root ≤ x
    · have hneg := eval_mul_nonpos_of_unique_root hp hroot ⟨hlow, hlo⟩ (fun t ht he => by
        by_contra! hne
        have heq : |t - root| ≤ δ := abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
        linarith [hsep t root he hroot hne])
      exact hpL (by simpa only [mul_comm] using hneg)
    · have hneg := eval_mul_nonpos_of_unique_root hp hroot ⟨le_of_not_ge hlo, hhigh⟩
        (fun t ht he => by
          by_contra! hne
          have heq : |t - root| ≤ δ :=
            abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
          linarith [hsep t root he hroot hne])
      exact hpR hneg

end PolynomialSystems
