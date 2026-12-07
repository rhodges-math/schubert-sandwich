import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Variation
import Mathlib.Tactic.Linarith

/-! # Local jumps of a Sturm query at roots of its first polynomial -/

namespace PolynomialSystems

open Filter Polynomial
open scoped Topology

noncomputable section

/-- A simple root contributes the sign of the tested value. -/
def sturmQueryWeight (p g : Polynomial ℝ) (t : ℝ) : ℤ :=
  if p.eval t = 0 then (if 0 < g.eval t then 1 else -1) else 0

private theorem sturmVariation_first_pair {p q : Polynomial ℝ} {x : ℝ} {a b : Bool}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (ha : evaluationSign (p.eval x) = some a) (hb : evaluationSign (q.eval x) = some b) :
    sturmVariation p q x =
      (if a = b then 0 else 1) + sturmVariation q ((-p) % q) x := by
  unfold sturmVariation sturmSignList
  rw [sturmSeq_cons hp, List.map_cons, ha, sturmSeq_cons hq, List.map_cons, hb]
  exact signVariation_cons_pair a b _

private theorem sturm_first_pair_jump {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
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
theorem sturmVariation_local_jump {p q g : Polynomial ℝ} {t : ℝ}
    (hcop : IsCoprime p q) (hp : p ≠ 0)
    (hprod : p.eval t = 0 → q.eval t = p.derivative.eval t * g.eval t) :
    ∃ δ > 0, ∀ {x y : ℝ}, t - δ < x → x < t → t < y → y < t + δ →
      (sturmVariation p q x : ℤ) - sturmVariation p q y = sturmQueryWeight p g t := by
  by_cases ht : p.eval t = 0
  · have hqev : q.eval t ≠ 0 := (coprime_eval_disjoint hcop t).resolve_left (fun h => h ht)
    have hq : q ≠ 0 := fun he => hqev (by simp [he])
    have hprodne : p.derivative.eval t * g.eval t ≠ 0 := hprod ht ▸ hqev
    obtain ⟨hder, hg⟩ := mul_ne_zero_iff.mp hprodne
    let b := decide (0 < q.eval t)
    have hb : evaluationSign (q.eval t) = some b := by simp [evaluationSign, hqev, b]
    have hside := eventually_simpleRoot_sign (show p.IsRoot t from ht) hder
    have hnext := eventually_polynomial_sign hqev
    have hstable := eventually_sturmVariation_stable (isCoprime_sturm_step hcop) hqev
    obtain ⟨δ, hδ, hδelim⟩ := Metric.eventually_nhds_iff.mp (hside.and (hnext.and hstable))
    refine ⟨δ, hδ, ?_⟩
    intro x y hxl hxt hty hyr
    have hx := hδelim (y := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hy := hδelim (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [sturmVariation_first_pair hp hq (hx.1.1 hxt) (hx.2.1.trans hb),
      sturmVariation_first_pair hp hq (hy.1.2 hty) (hy.2.1.trans hb), hx.2.2, hy.2.2]
    simp only [Nat.cast_add, add_sub_add_right_eq_sub, sturmQueryWeight, ite_eq_left ht, b,
      hprod ht]
    push_cast
    exact sturm_first_pair_jump hder hg
  · obtain ⟨δ, hδ, hδelim⟩ := Metric.eventually_nhds_iff.mp
      (eventually_sturmVariation_stable hcop ht)
    refine ⟨δ, hδ, ?_⟩
    intro x y hxl hxt hty hyr
    have hx := hδelim (y := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hy := hδelim (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    simp [hx, hy, sturmQueryWeight, ht]

end

end PolynomialSystems
