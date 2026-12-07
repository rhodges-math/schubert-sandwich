import Mathlib.Algebra.Polynomial.Sturm.Sequence
import Mathlib.Data.List.Chain
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

/-! # Local evaluation properties of a signed remainder sequence -/

namespace PolynomialSystems

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- Taking a signed Euclidean remainder preserves coprimality of the pair. -/
theorem isCoprime_sturm_step {p q : Polynomial K} (h : IsCoprime p q) :
    IsCoprime q ((-p) % q) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨b - a * ((-p) / q), -a, ?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div]
  calc
    _ = a * p + b * q := by ring
    _ = 1 := hab

/-- Coprime polynomials cannot both vanish at an evaluation point. -/
theorem coprime_eval_disjoint {p q : Polynomial K} (h : IsCoprime p q) (x : K) :
    p.eval x ≠ 0 ∨ q.eval x ≠ 0 := by
  by_cases hp : p.eval x = 0
  · right
    intro hq
    obtain ⟨a, b, hab⟩ := h
    have he := congrArg (Polynomial.eval x) hab
    simp [hp, hq] at he
  · exact Or.inl hp

/-- Two adjacent polynomials of a coprime Sturm chain have disjoint zero sets. -/
theorem sturmSeq_adjacent_eval_disjoint (x : K) {p q : Polynomial K} :
    IsCoprime p q →
      (sturmSeq p q).IsChain (fun a b => a.eval x ≠ 0 ∨ b.eval x ≠ 0) := by
  induction p, q using sturmSeq.induct
  next q => simp
  next p q hp ih =>
    intro h
    have htail := ih (isCoprime_sturm_step h)
    rw [sturmSeq_cons hp]
    by_cases hq : q = 0
    · simp [hq]
    · rw [sturmSeq_cons hq, List.isChain_cons_cons]
      refine ⟨coprime_eval_disjoint h x, ?_⟩
      simpa only [sturmSeq_cons hq] using htail

/-- The final entry in a coprime Sturm chain is an invertible polynomial. -/
theorem sturmSeq_last_isUnit {p q : Polynomial K} :
    IsCoprime p q → ∀ f, (sturmSeq p q).getLast? = some f → IsUnit f := by
  induction p, q using sturmSeq.induct
  next q => simp
  next p q hp ih =>
    intro h f hf
    by_cases hq : q = 0
    · subst q
      have he : p = f := by simpa [hp] using hf
      exact he ▸ isCoprime_zero_right.mp h
    · apply ih (isCoprime_sturm_step h) f
      rw [sturmSeq_cons hp, sturmSeq_cons hq, List.getLast?_cons_cons] at hf
      rw [sturmSeq_cons hq]
      exact hf

omit [DecidableEq K] in
private theorem sturm_step_eval {p q : Polynomial K} (x : K) (h : q.eval x = 0) :
    ((-p) % q).eval x = -p.eval x := by
  rw [EuclideanDomain.mod_eq_sub_mul_div]
  simp [h]

/-- The third entry of each consecutive triple is the signed remainder of the first two. -/
theorem sturmSeq_triple_eq_remainder {p q : Polynomial K} :
    ∀ (pre tail : List (Polynomial K)) (a b c : Polynomial K),
      sturmSeq p q = pre ++ (a :: b :: c :: tail) →
      c = (-a) % b := by
  induction p, q using sturmSeq.induct
  next q =>
    intro pre tail a b c h
    have he := congrArg List.length h
    simp only [sturmSeq_zero_left, List.length_nil, List.length_append, List.length_cons] at he
    omega
  next p q hp ih =>
    intro pre tail a b c h
    rw [sturmSeq_cons hp] at h
    cases pre with
    | cons first rest =>
      have ht : sturmSeq q ((-p) % q) = rest ++ (a :: b :: c :: tail) :=
        (List.cons.inj h).2
      exact ih rest tail a b c ht
    | nil =>
      rw [List.nil_append] at h
      have hq : q ≠ 0 := by
        intro hq
        simp [hq] at h
      rw [sturmSeq_cons hq] at h
      have hr : (-p) % q ≠ 0 := by
        intro hr
        simp [hr] at h
      rw [sturmSeq_cons hr] at h
      obtain ⟨ha, htail⟩ := List.cons.inj h
      obtain ⟨he, hrest⟩ := List.cons.inj htail
      have hc := (List.cons.inj hrest).1
      rw [← ha, ← he, ← hc]

/-- The outer evaluations of a Sturm triple are opposite at a zero of its middle entry. -/
theorem sturmSeq_triple_eval (x : K) {p q : Polynomial K}
    (pre tail : List (Polynomial K)) (a b c : Polynomial K)
    (h : sturmSeq p q = pre ++ (a :: b :: c :: tail)) (hb : b.eval x = 0) :
    c.eval x = -a.eval x := by
  rw [sturmSeq_triple_eq_remainder pre tail a b c h]
  exact sturm_step_eval x hb

end PolynomialSystems
