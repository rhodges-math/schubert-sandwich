
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Multiset.AddSub

/-! # Accuracy of the finite balanced splitting recursion -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- A degree-zero leaf contributes nothing and a monic linear leaf contributes
its exact root. Higher-degree nodes use the two approximate monic factors. -/
noncomputable def neffSplitLeaves {K : Type*} [Field K]
    (split : K[X] → K[X] × K[X]) (depth : ℕ) (p : K[X]) : List K :=
  if p.natDegree = 1 then [-p.coeff 0] else
    if p.natDegree = 0 then [] else
      match depth with
      | 0 => []
      | d + 1 => neffSplitLeaves split d (split p).1 ++ neffSplitLeaves split d (split p).2

private theorem multisetRel_comp {α β γ : Type*} {r : α → β → Prop} {s : β → γ → Prop}
    {t : α → γ → Prop} (compat : ∀ a b c, r a b → s b c → t a c)
    {as : Multiset α} {bs : Multiset β} {cs : Multiset γ}
    (hab : Multiset.Rel r as bs) (hbc : Multiset.Rel s bs cs) : Multiset.Rel t as cs := by
  induction hab generalizing cs with
  | zero =>
    rw [Multiset.rel_zero_left.mp hbc]
    exact Multiset.Rel.zero
  | cons hxy hrest ih =>
    obtain ⟨z, tail, hyz, htail, rfl⟩ := Multiset.rel_cons_left.mp hbc
    exact Multiset.Rel.cons (compat _ _ _ hxy hyz) (ih htail)

private theorem neffSplitLeaves_small_degree_accuracy {K : Type*} [Field K] (cast : K →+* ℝ)
    {p : K[X]} (hm : p.Monic) (split : K[X] → K[X] × K[X]) (depth : ℕ)
    (hdegree : p.natDegree ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    Multiset.Rel (fun x y : ℝ => |x - y| ≤ ε) (p.map cast).roots
      ((neffSplitLeaves split depth p).map cast : Multiset ℝ) := by
  have h : p.natDegree = 0 ∨ p.natDegree = 1 := by omega
  rcases h with h0 | h1
  · have he := eq_C_of_natDegree_eq_zero h0
    have hr : (p.map cast).roots = 0 := by rw [he, map_C, roots_C]
    have hs : neffSplitLeaves split depth p = [] := by
      cases depth <;> simp [neffSplitLeaves, h0]
    rw [hr, hs]
    exact Multiset.Rel.zero
  · have hroots : (p.map cast).roots = {-cast (p.coeff 0)} := by
      nth_rewrite 1 [hm.eq_X_add_C h1]
      rw [Polynomial.map_add, map_X, map_C, roots_X_add_C]
    have hs : neffSplitLeaves split depth p = [-p.coeff 0] := by
      cases depth <;> simp [neffSplitLeaves, h1]
    rw [hroots, hs, List.map_singleton, map_neg, Multiset.coe_singleton]
    apply Multiset.Rel.cons
    · simpa using hε
    · exact Multiset.Rel.zero

/-- Each level of the split consumes at most its stated matching error. The
geometric degree budget ensures no nonlinear leaf remains at the final depth. -/
theorem neffSplitLeaves_accuracy {K : Type*} [Field K] (cast : K →+* ℝ)
    (split : K[X] → K[X] × K[X]) (valid : K[X] → Prop)
    {ε : ℝ} (hε : 0 ≤ ε) (hmonic : ∀ p, valid p → p.Monic)
    (hsplit : ∀ p, valid p → 2 ≤ p.natDegree →
      let children := split p
      valid children.1 ∧ valid children.2 ∧
      24 * children.1.natDegree ≤ 23 * p.natDegree ∧
      24 * children.2.natDegree ≤ 23 * p.natDegree ∧
      Multiset.Rel (fun x y : ℝ => |x - y| ≤ ε) (p.map cast).roots
        ((children.1.map cast).roots + (children.2.map cast).roots))
    (depth : ℕ) (p : K[X]) (hp : valid p)
    (hdepth : (23 / 24 : ℝ) ^ depth * p.natDegree < 2) :
    Multiset.Rel (fun x y : ℝ => |x - y| ≤ (depth : ℝ) * ε)
      (p.map cast).roots ((neffSplitLeaves split depth p).map cast : Multiset ℝ) := by
  induction depth generalizing p with
  | zero =>
    apply neffSplitLeaves_small_degree_accuracy cast (hmonic p hp) _ _
    · have h : (p.natDegree : ℝ) < 2 := by simpa using hdepth
      exact Nat.le_of_lt_succ (by exact_mod_cast h)
    · positivity
  | succ depth ih =>
    by_cases hs : p.natDegree ≤ 1
    · exact neffSplitLeaves_small_degree_accuracy cast (hmonic p hp) _ _ hs (by positivity)
    have hb : 2 ≤ p.natDegree := by omega
    obtain ⟨hl, hr, hld, hrd, hrel⟩ := hsplit p hp hb
    have childBudget (q : K[X]) (hq : 24 * q.natDegree ≤ 23 * p.natDegree) :
        (23 / 24 : ℝ) ^ depth * q.natDegree < 2 := by
      have hcast : (24 : ℝ) * q.natDegree ≤ 23 * p.natDegree := by exact_mod_cast hq
      have hle : (q.natDegree : ℝ) ≤ (23 / 24 : ℝ) * p.natDegree := by linarith
      calc
        _ ≤ (23 / 24 : ℝ) ^ depth * ((23 / 24 : ℝ) * p.natDegree) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (23 / 24 : ℝ) ^ (depth + 1) * p.natDegree := by rw [pow_succ, mul_assoc]
        _ < _ := hdepth
    have hleft := ih (split p).1 hl (childBudget _ hld)
    have hright := ih (split p).2 hr (childBudget _ hrd)
    have htail := hleft.add hright
    simp only [neffSplitLeaves, show p.natDegree ≠ 1 by omega, show p.natDegree ≠ 0 by omega,
      ↓reduceIte, List.map_append]
    apply multisetRel_comp _ hrel htail
    intro x y z hxy hyz
    have h := abs_sub_le x y z
    push_cast
    linarith

end PolynomialSystems
