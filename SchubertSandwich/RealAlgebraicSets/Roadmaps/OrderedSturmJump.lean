import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmVariation
import Mathlib.Tactic.Linarith

/-! # Local jumps of a Sturm query at roots of its first polynomial -/

namespace PolynomialSystems

open Filter Polynomial
open scoped Topology

noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A simple root contributes the sign of the tested value. -/
def orderedSturmQueryWeight (p g : Polynomial K) (t : K) : ℤ :=
  if p.eval t = 0 then (if 0 < g.eval t then 1 else -1) else 0

omit [IsStrictOrderedRing K] in
private theorem orderedSturmVariation_first_pair {p q : Polynomial K} {x : K} {a b : Bool}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (ha : orderedEvaluationSign (p.eval x) = some a) (hb : orderedEvaluationSign (q.eval x) =
      some b) :
    orderedSturmVariation p q x =
      (if a = b then 0 else 1) + orderedSturmVariation q ((-p) % q) x := by
  unfold orderedSturmVariation orderedSturmSignList
  rw [sturmSeq_cons hp, List.map_cons, ha, sturmSeq_cons hq, List.map_cons, hb]
  exact signVariation_cons_pair a b _

private theorem sturm_first_pair_jump {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    ((if decide (u < 0) = decide (0 < u * v) then 0 else 1) : ℤ) -
        (if decide (0 < u) = decide (0 < u * v) then 0 else 1) =
      if 0 < v then 1 else -1 := by
  rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_or_gt_of_ne hv with hv | hv
  · simp [hu, hv.not_gt, hu.not_gt, mul_pos_of_neg_of_neg hu hv]
  · simp [hu, hv, hu.not_gt, (mul_neg_of_neg_of_pos hu hv).not_gt]
  · simp [hu, hu.not_gt, hv.not_gt, (mul_neg_of_pos_of_neg hu hv).not_gt]
  · simp [hu, hu.not_gt, hv, mul_pos hu hv]

/-- The signed jump matches the value being queried at every simple root of p.
Off the roots of p the variation is locally constant. -/
theorem orderedSturmVariation_local_jump {p q g : Polynomial K} {t : K}
    (hcop : IsCoprime p q) (hp : p ≠ 0)
    (hprod : p.eval t = 0 → q.eval t = p.derivative.eval t * g.eval t) :
    ∃ δ > 0, ∀ {x y : K}, t - δ < x → x < t → t < y → y < t + δ →
      (orderedSturmVariation p q x : ℤ) - orderedSturmVariation p q y = orderedSturmQueryWeight p g
        t := by
  let : TopologicalSpace K := Preorder.topology K
  let : OrderTopology K := ⟨rfl⟩
  by_cases ht : p.eval t = 0
  · have hqev : q.eval t ≠ 0 := (coprime_eval_disjoint hcop t).resolve_left (fun h => h ht)
    have hq : q ≠ 0 := fun he => hqev (by simp [he])
    have hprodne : p.derivative.eval t * g.eval t ≠ 0 := hprod ht ▸ hqev
    obtain ⟨hder, hg⟩ := mul_ne_zero_iff.mp hprodne
    let b := decide (0 < q.eval t)
    have hb : orderedEvaluationSign (q.eval t) = some b := by simp [orderedEvaluationSign, hqev, b]
    have hside := eventually_ordered_simpleRoot_sign (show p.IsRoot t from ht) hder
    have hnext := eventually_ordered_polynomial_sign hqev
    have hstable := eventually_orderedSturmVariation_stable (isCoprime_sturm_step hcop) hqev
    obtain ⟨δ, hδ, hδelim⟩ := (nhds_basis_abs_sub_lt t).eventually_iff.mp (hside.and
      (hnext.and hstable))
    refine ⟨δ, hδ, ?_⟩
    intro x y hxl hxt hty hyr
    have hx := hδelim (x := x) (by change |x - t| < δ; rw [abs_lt]; constructor <;> linarith)
    have hy := hδelim (x := y) (by change |y - t| < δ; rw [abs_lt]; constructor <;> linarith)
    rw [orderedSturmVariation_first_pair hp hq (hx.1.1 hxt) (hx.2.1.trans hb),
      orderedSturmVariation_first_pair hp hq (hy.1.2 hty) (hy.2.1.trans hb), hx.2.2, hy.2.2]
    simp only [Nat.cast_add, add_sub_add_right_eq_sub, orderedSturmQueryWeight, ite_eq_left ht, b,
      hprod ht]
    push_cast
    exact sturm_first_pair_jump hder hg
  · obtain ⟨δ, hδ, hδelim⟩ := (nhds_basis_abs_sub_lt t).eventually_iff.mp
      (eventually_orderedSturmVariation_stable hcop ht)
    refine ⟨δ, hδ, ?_⟩
    intro x y hxl hxt hty hyr
    have hx := hδelim (x := x) (by change |x - t| < δ; rw [abs_lt]; constructor <;> linarith)
    have hy := hδelim (x := y) (by change |y - t| < δ; rw [abs_lt]; constructor <;> linarith)
    simp [hx, hy, orderedSturmQueryWeight, ht]

end

end PolynomialSystems
