import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Order.Hom.Set
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedPolynomialIVT

/-! # Continuation of sorted simple real roots over ordered fields -/

namespace RealAlgebraicSets

open Set Filter Polynomial
open scoped Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K]

/-- At a simple root, evaluation on the left and on the right have
opposite signs within one neighborhood of the root. -/
theorem exists_opposite_eval_near_simple_root (p : Polynomial K)
    {x : K} (hx : p.IsRoot x) (hsimple : p.derivative.eval x ≠ 0) :
    ∃ δ > 0, ∀ a ∈ Ioo (x - δ) x, ∀ b ∈ Ioo x (x + δ), p.eval a * p.eval b < 0 := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hx
  have hq' : p.derivative.eval x = q.eval x := by
    rw [hq, derivative_mul]
    simp
  have hn : q.eval x ≠ 0 := hq' ▸ hsimple
  have hnear : ∀ᶠ y in 𝓝 x, 0 < q.eval x * q.eval y :=
    ((continuous_const.mul q.continuous).continuousAt : ContinuousAt _ x).eventually
      (Ioi_mem_nhds (mul_self_pos.mpr hn))
  obtain ⟨δ, hδ, hconstant⟩ := (nhds_basis_abs_sub_lt x).mem_iff.mp hnear
  refine ⟨δ, hδ, fun a ha b hb => ?_⟩
  have ha' : |a - x| < δ := abs_lt.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hb' : |b - x| < δ := abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hab : 0 < q.eval a * q.eval b := by
    rcases lt_or_gt_of_ne hn with hn' | hp'
    · exact mul_pos_of_neg_of_neg ((mul_pos_iff.mp (hconstant ha')).resolve_left
        (fun h => (not_lt_of_gt hn') h.1)).2
        ((mul_pos_iff.mp (hconstant hb')).resolve_left (fun h => (not_lt_of_gt hn') h.1)).2
    · exact mul_pos ((mul_pos_iff.mp (hconstant ha')).resolve_right
        (fun h => (not_lt_of_gt hp') h.1)).2
        ((mul_pos_iff.mp (hconstant hb')).resolve_right (fun h => (not_lt_of_gt hp') h.1)).2
  rw [hq]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  have hmul : (a - x) * q.eval a * ((b - x) * q.eval b) =
      ((a - x) * (b - x)) * (q.eval a * q.eval b) := by ring
  rw [hmul]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ha.2) (sub_pos.mpr hb.1)) hab

omit [TopologicalSpace K] [OrderTopology K] in
private theorem exists_ordered_root_intervals {N : ℕ} (r : Fin N → K) (hr : StrictMono r)
    (δ : Fin N → K) (hδ : ∀ i, 0 < δ i) (ε : K) (hε : 0 < ε) :
    ∃ d > 0, d < ε ∧ (∀ i, d < δ i) ∧
      ∀ i j, i < j → r i + d < r j - d := by
  classical
  let gaps := (Finset.univ.filter fun ij : Fin N × Fin N => ij.1 < ij.2).image
    (fun ij => (r ij.2 - r ij.1) / 3)
  let lows := insert ε ((Finset.univ.image δ) ∪ gaps)
  have hlo : lows.Nonempty := ⟨ε, Finset.mem_insert_self _ _⟩
  let d := lows.min' hlo
  have hd : 0 < d := by
    change 0 < lows.min' hlo
    rcases Finset.mem_insert.mp (lows.min'_mem hlo) with h | h
    · rwa [h]
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        rw [← hi]
        exact hδ i
      · obtain ⟨⟨i, j⟩, hij, h⟩ := Finset.mem_image.mp h
        rw [← h]
        exact div_pos (sub_pos.mpr (hr (Finset.mem_filter.mp hij).2)) (by norm_num)
  refine ⟨d / 2, half_pos hd, ?_, ?_, ?_⟩
  · exact (half_lt_self hd).trans_le (lows.min'_le _ (Finset.mem_insert_self _ _))
  · intro i
    exact (half_lt_self hd).trans_le (lows.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  · intro i j hij
    have h : (r j - r i) / 3 ∈ gaps :=
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
    have hmin := lows.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    change d ≤ (r j - r i) / 3 at hmin
    linarith

/-- Sorted root functions are continuous wherever they enumerate a fixed
number of simple roots, provided the polynomial evaluations vary continuously. -/
theorem continuousOn_sorted_roots [IsRealClosed K] (hK : HasQuadraticFactors K)
    {A : Type*} [TopologicalSpace A] {S : Set A} {N : ℕ} (p : A → Polynomial K) (r : A → Fin N → K)
    (hcontinuous : ∀ y : K, ContinuousOn (fun t => (p t).eval y) S)
    (hsorted : ∀ t ∈ S, StrictMono (r t))
    (hroot : ∀ t ∈ S, ∀ i, (p t).IsRoot (r t i))
    (hcomplete : ∀ t ∈ S, ∀ x, (p t).IsRoot x → ∃ i, r t i = x)
    (hsimple : ∀ t ∈ S, ∀ i, (p t).derivative.eval (r t i) ≠ 0) (j : Fin N) :
    ContinuousOn (fun t => r t j) S := by
  classical
  intro t ht
  apply ((nhds_basis_abs_sub_lt (r t j)).tendsto_right_iff).mpr
  intro ε hε
  choose δ hδ hsign using fun i => exists_opposite_eval_near_simple_root
    (p t) (hroot t ht i) (hsimple t ht i)
  obtain ⟨d, hd, hdε, hdδ, hgap⟩ := exists_ordered_root_intervals (r t) (hsorted t ht) δ hδ ε hε
  let a (i : Fin N) := r t i - d
  let b (i : Fin N) := r t i + d
  have hstrict (i : Fin N) : (p t).eval (a i) * (p t).eval (b i) < 0 := by
    apply hsign i
    · exact ⟨by dsimp [a]; linarith [hdδ i], by dsimp [a]; linarith⟩
    · exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith [hdδ i]⟩
  have hnear (i : Fin N) : ∀ᶠ u in 𝓝[S] t, (p u).eval (a i) * (p u).eval (b i) < 0 :=
    ((hcontinuous (a i) t ht).mul (hcontinuous (b i) t ht)).tendsto.eventually (Iio_mem_nhds
      (hstrict i))
  filter_upwards [eventually_all.mpr hnear, self_mem_nhdsWithin (s := S) (a := t)] with u hu hsu
  have hab (i : Fin N) : a i < b i := by dsimp [a, b]; linarith
  choose z hz hzroot using fun i =>
    exists_poly_root_of_eval_mul_neg hK (hab i).le (hu i)
  choose idx hidx using fun i => hcomplete u hsu (z i) (hzroot i)
  have hmono : StrictMono idx := by
    intro i k hik
    apply (hsorted u hsu).lt_iff_lt.mp
    rw [hidx, hidx]
    exact (hz i).2.trans (lt_trans (hgap i k hik) (hz k).1)
  have hsurj : Function.Surjective idx := Finite.injective_iff_surjective.mp hmono.injective
  have he : idx = id := (hmono.range_inj_of_wellFoundedLT strictMono_id).mp (by
    rw [hsurj.range_eq, Set.range_id])
  have hj : r u j = z j := by simpa [he] using hidx j
  have hclose : |r u j - r t j| < d := by
    rw [hj]
    have ha : r t j - d < z j := (hz j).1
    have hb : z j < r t j + d := (hz j).2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact hclose.trans hdε

end RealAlgebraicSets
