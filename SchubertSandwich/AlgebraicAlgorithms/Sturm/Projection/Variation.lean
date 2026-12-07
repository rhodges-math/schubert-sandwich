import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.Signs
import SchubertSandwich.PolynomialSystems.Roadmaps.SignVariation
import SchubertSandwich.PolynomialSystems.Elimination.SturmChain

/-! # Stability of variation within a coprime Sturm chain -/

namespace PolynomialSystems

open Filter Polynomial
open scoped Topology

noncomputable section

/-- The signed evaluations of the entries in a Sturm chain at a real point. -/
def sturmSignList (p q : Polynomial ℝ) (x : ℝ) : List (Option Bool) :=
  (sturmSeq p q).map fun f => evaluationSign (f.eval x)

/-- The variation of a Sturm chain at a real point, omitting zero evaluations. -/
def sturmVariation (p q : Polynomial ℝ) (x : ℝ) : ℕ :=
  signVariation (sturmSignList p q x)

private theorem eventually_keep_polynomial_signs (seq : List (Polynomial ℝ)) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, List.Forall₂ (fun a b => a = none ∨ a = b)
      (seq.map fun f => evaluationSign (f.eval x))
      (seq.map fun f => evaluationSign (f.eval y)) := by
  induction seq with
  | nil => exact Filter.Eventually.of_forall fun _ => List.Forall₂.nil
  | cons f tail ih =>
    by_cases hz : f.eval x = 0
    · filter_upwards [ih] with y hy
      exact List.Forall₂.cons (Or.inl ((evaluationSign_eq_none_iff _).mpr hz)) hy
    · filter_upwards [eventually_polynomial_sign hz, ih] with y hy he
      exact List.Forall₂.cons (Or.inr hy.symm) he

private theorem sturmSignTail_from_eval {p q : Polynomial ℝ} {x : ℝ}
    {b : Bool} {tail : List (Option Bool)} (hcop : IsCoprime p q)
    (h : sturmSignList p q x = some b :: tail) :
    SturmSignTail b tail := by
  have hp : p ≠ 0 := by
    intro hp
    simp [sturmSignList, hp] at h
  apply sturmSignTail_of_neighbors
  · cases he : (sturmSeq p q).getLast? with
    | none =>
      exact (hp (sturmSeq_eq_nil_iff.mp (List.getLast?_eq_none_iff.mp he))).elim
    | some f =>
      have hunit := sturmSeq_last_isUnit hcop f he
      have hf : f.eval x ≠ 0 := isUnit_iff_ne_zero.mp (hunit.map (Polynomial.evalRingHom x))
      refine ⟨decide (0 < f.eval x), ?_⟩
      rw [← h, sturmSignList, List.getLast?_map, he]
      simp [evaluationSign, hf]
  · intro before after left right eq
    have hsplit :
        ((sturmSeq p q).map fun f => evaluationSign (f.eval x)) =
          before ++ (left :: none :: right :: after) := h.trans eq
    obtain ⟨pre, suffix, hchain, _, hsigns⟩ := List.map_eq_append_iff.mp hsplit
    obtain ⟨A, sa, eA, hA, ha⟩ := List.map_eq_cons_iff.mp hsigns
    obtain ⟨B, sb, eB, hB, hb⟩ := List.map_eq_cons_iff.mp ha
    obtain ⟨C, sc, eC, hC, _⟩ := List.map_eq_cons_iff.mp hb
    rw [eA, eB, eC] at hchain
    have hz : B.eval x = 0 := (evaluationSign_eq_none_iff _).mp hB
    have hadj : A.eval x ≠ 0 ∨ B.eval x ≠ 0 :=
      List.isChain_iff_forall_rel_of_append_cons_cons.mp
        (sturmSeq_adjacent_eval_disjoint x hcop) hchain
    have hne : A.eval x ≠ 0 := hadj.resolve_right (fun hne => hne hz)
    have hc : C.eval x = -A.eval x := sturmSeq_triple_eval x pre sc A B C hchain hz
    have hs : evaluationSign (A.eval x) = some (decide (0 < A.eval x)) := by
      simp [evaluationSign, hne]
    refine ⟨decide (0 < A.eval x), hA.symm.trans hs, ?_⟩
    rw [← hC, hc, evaluationSign_negate, hs, Option.map_some]

/-- The variation of a coprime Sturm chain is locally constant off the
roots of its first polynomial. -/
theorem eventually_sturmVariation_stable {p q : Polynomial ℝ} {x : ℝ}
    (hcop : IsCoprime p q) (hp : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, sturmVariation p q y = sturmVariation p q x := by
  have hp0 : p ≠ 0 := fun he => hp (by simp [he])
  let b := decide (0 < p.eval x)
  let tail := (sturmSeq q ((-p) % q)).map fun f => evaluationSign (f.eval x)
  have hs : sturmSignList p q x = some b :: tail := by
    simp [sturmSignList, sturmSeq_cons hp0, evaluationSign, hp, b, tail]
  have htail := sturmSignTail_from_eval hcop hs
  filter_upwards [eventually_keep_polynomial_signs (sturmSeq p q) x] with y hy
  change List.Forall₂ (fun a b => a = none ∨ a = b) (sturmSignList p q x)
    (sturmSignList p q y) at hy
  rw [hs] at hy
  obtain ⟨head, rest, hhead, hr, hsign⟩ := List.forall₂_cons_left_iff.mp hy
  have hb : some b = head := hhead.resolve_left (by simp)
  unfold sturmVariation
  rw [hsign, hs, ← hb]
  exact htail.variation_eq hr

end

end PolynomialSystems
