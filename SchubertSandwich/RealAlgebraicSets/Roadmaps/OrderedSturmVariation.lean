import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmSigns
import SchubertSandwich.PolynomialSystems.Roadmaps.SignVariation
import SchubertSandwich.PolynomialSystems.Elimination.SturmChain

/-! # Stability of variation within a coprime Sturm chain -/

namespace PolynomialSystems

open Filter Polynomial
open scoped Topology

noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The signed evaluations of the entries in a Sturm chain at a point of an ordered field. -/
def orderedSturmSignList (p q : Polynomial K) (x : K) : List (Option Bool) :=
  (sturmSeq p q).map fun f => orderedEvaluationSign (f.eval x)

/-- The variation of a Sturm chain at a point of an ordered field, omitting zero evaluations. -/
def orderedSturmVariation (p q : Polynomial K) (x : K) : ℕ :=
  signVariation (orderedSturmSignList p q x)

private theorem eventually_keep_polynomial_signs [TopologicalSpace K] [OrderTopology K]
    (seq : List (Polynomial K)) (x : K) :
    ∀ᶠ y in 𝓝 x, List.Forall₂ (fun a b => a = none ∨ a = b)
      (seq.map fun f => orderedEvaluationSign (f.eval x))
      (seq.map fun f => orderedEvaluationSign (f.eval y)) := by
  induction seq with
  | nil => exact Filter.Eventually.of_forall fun _ => List.Forall₂.nil
  | cons f tail ih =>
    by_cases hz : f.eval x = 0
    · filter_upwards [ih] with y hy
      exact List.Forall₂.cons (Or.inl ((orderedEvaluationSign_eq_none_iff _).mpr hz)) hy
    · filter_upwards [eventually_ordered_polynomial_sign hz, ih] with y hy he
      exact List.Forall₂.cons (Or.inr hy.symm) he

private theorem sturmSignTail_from_eval {p q : Polynomial K} {x : K}
    {b : Bool} {tail : List (Option Bool)} (hcop : IsCoprime p q)
    (h : orderedSturmSignList p q x = some b :: tail) :
    SturmSignTail b tail := by
  have hp : p ≠ 0 := by
    intro hp
    simp [orderedSturmSignList, hp] at h
  apply sturmSignTail_of_neighbors
  · cases he : (sturmSeq p q).getLast? with
    | none =>
      exact (hp (sturmSeq_eq_nil_iff.mp (List.getLast?_eq_none_iff.mp he))).elim
    | some f =>
      have hunit := sturmSeq_last_isUnit hcop f he
      have hf : f.eval x ≠ 0 := isUnit_iff_ne_zero.mp (hunit.map (Polynomial.evalRingHom x))
      refine ⟨decide (0 < f.eval x), ?_⟩
      rw [← h, orderedSturmSignList, List.getLast?_map, he]
      simp [orderedEvaluationSign, hf]
  · intro before after left right eq
    have hsplit :
        ((sturmSeq p q).map fun f => orderedEvaluationSign (f.eval x)) =
          before ++ (left :: none :: right :: after) := h.trans eq
    obtain ⟨pre, suffix, hchain, _, hsigns⟩ := List.map_eq_append_iff.mp hsplit
    obtain ⟨A, sa, eA, hA, ha⟩ := List.map_eq_cons_iff.mp hsigns
    obtain ⟨B, sb, eB, hB, hb⟩ := List.map_eq_cons_iff.mp ha
    obtain ⟨C, sc, eC, hC, _⟩ := List.map_eq_cons_iff.mp hb
    rw [eA, eB, eC] at hchain
    have hz : B.eval x = 0 := (orderedEvaluationSign_eq_none_iff _).mp hB
    have hadj : A.eval x ≠ 0 ∨ B.eval x ≠ 0 :=
      List.isChain_iff_forall_rel_of_append_cons_cons.mp
        (sturmSeq_adjacent_eval_disjoint x hcop) hchain
    have hne : A.eval x ≠ 0 := hadj.resolve_right (fun hne => hne hz)
    have hc : C.eval x = -A.eval x := sturmSeq_triple_eval x pre sc A B C hchain hz
    have hs : orderedEvaluationSign (A.eval x) = some (decide (0 < A.eval x)) := by
      simp [orderedEvaluationSign, hne]
    refine ⟨decide (0 < A.eval x), hA.symm.trans hs, ?_⟩
    rw [← hC, hc, orderedEvaluationSign_negate, hs, Option.map_some]

/-- The variation of a coprime Sturm chain is locally constant off the
roots of its first polynomial. -/
theorem eventually_orderedSturmVariation_stable [TopologicalSpace K] [OrderTopology K]
    {p q : Polynomial K} {x : K}
    (hcop : IsCoprime p q) (hp : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, orderedSturmVariation p q y = orderedSturmVariation p q x := by
  have hp0 : p ≠ 0 := fun he => hp (by simp [he])
  let b := decide (0 < p.eval x)
  let tail := (sturmSeq q ((-p) % q)).map fun f => orderedEvaluationSign (f.eval x)
  have hs : orderedSturmSignList p q x = some b :: tail := by
    simp [orderedSturmSignList, sturmSeq_cons hp0, orderedEvaluationSign, hp, b, tail]
  have htail := sturmSignTail_from_eval hcop hs
  filter_upwards [eventually_keep_polynomial_signs (sturmSeq p q) x] with y hy
  change List.Forall₂ (fun a b => a = none ∨ a = b) (orderedSturmSignList p q x)
    (orderedSturmSignList p q y) at hy
  rw [hs] at hy
  obtain ⟨head, rest, hhead, hr, hsign⟩ := List.forall₂_cons_left_iff.mp hy
  have hb : some b = head := hhead.resolve_left (by simp)
  unfold orderedSturmVariation
  rw [hsign, hs, ← hb]
  exact htail.variation_eq hr

end

end PolynomialSystems
