
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.OrderStatistic
import Mathlib.Analysis.Complex.Basic

/-! # A balanced pair of conjugate triangles -/

namespace PolynomialSystems

open Finset
open scoped Classical

/-- The two closed splitting cones of positive slope based at a real point. -/
def splittingCone (right : Bool) (x slope : ℝ) (z : ℂ) : Prop :=
  |z.im| ≤ slope * (if right then z.re - x else x - z.re)

/-- The diamond formed by the two conjugate triangles about the real axis. -/
def inBalancedDiamond (center height slope : ℝ) (z : ℂ) : Prop :=
  |z.im| + slope * |z.re - center| ≤ height

private theorem diamond_filter_card {ι : Type*} [Fintype ι] (left right : ι → ℝ)
    {low high : ℝ} {quota : ℕ}
    (hl : (univ.filter fun i => left i < low).card < quota)
    (hr : (univ.filter fun i => high < right i).card < quota) :
    Fintype.card ι - 2 * (quota - 1) ≤
      (univ.filter fun i => low ≤ left i ∧ right i ≤ high).card := by
  classical
  let A := univ.filter fun i => low ≤ left i ∧ right i ≤ high
  have heq : (univ : Finset ι) \ A =
      (univ.filter fun i => left i < low) ∪ (univ.filter fun i => high < right i) := by
    ext i
    simp only [A, mem_sdiff, mem_union, mem_filter, mem_univ, true_and, not_and_or, not_le]
  have hsum := Finset.card_sdiff_add_card_eq_card (show A ⊆ univ from Finset.subset_univ _)
  rw [heq, Finset.card_univ] at hsum
  have hbound := Finset.card_union_le (univ.filter fun i => left i < low)
    (univ.filter fun i => high < right i)
  change _ ≤ A.card
  omega

private theorem inBalancedDiamond_iff {c h slope : ℝ} (hslope : 0 < slope) (z : ℂ) :
    inBalancedDiamond c h slope z ↔
      slope * c - h ≤ slope * z.re - |z.im| ∧ slope * z.re + |z.im| ≤ slope * c + h := by
  unfold inBalancedDiamond
  rw [show slope * |z.re - c| = |slope * (z.re - c)| by rw [abs_mul, abs_of_pos hslope]]
  have hdiamond : |z.im| + |slope * (z.re - c)| ≤ h ↔ |slope * (z.re - c)| ≤ h - |z.im| := by
    constructor <;> intro hcmp <;> linarith
  rw [hdiamond, abs_le]
  constructor
  · intro ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩
  · intro ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩

/-- For distinct roots, two opposite order statistics give a positive-height diamond
containing all but at most twice the strict rank count, with a full quota excluded
from either closed splitting cone at a point strictly inside the base. -/
theorem exists_balancedDiamond {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (hinj : Function.Injective roots) {slope : ℝ} (hslope : 0 < slope)
    {quota : ℕ} (hquota : 0 < quota) (hsize : 2 * (quota - 1) + 2 ≤ Fintype.card ι)
    {radius : ℝ} (hbound : ∀ i, ‖roots i‖ ≤ radius) :
    ∃ c h : ℝ, 0 < h ∧ h ≤ (slope + 1) * radius ∧
      Fintype.card ι - 2 * (quota - 1) ≤
        (univ.filter fun i => inBalancedDiamond c h slope (roots i)).card ∧
      ∀ x t : ℝ, |x - c| < h / slope → 0 < t → t ≤ slope →
        ∀ side : Bool,
          (univ.filter fun i => splittingCone side x t (roots i)).card ≤ Fintype.card ι -
            quota := by
  classical
  let L := fun i => slope * (roots i).re - |(roots i).im|
  let U := fun i => slope * (roots i).re + |(roots i).im|
  have hq : quota ≤ Fintype.card ι := by omega
  obtain ⟨low, hlow, hless⟩ := exists_rank_cut L hquota hq
  obtain ⟨high, hhigh, hmore⟩ := exists_upper_rank_cut U hquota hq
  let good := univ.filter fun i => low ≤ L i ∧ U i ≤ high
  have hgood : Fintype.card ι - 2 * (quota - 1) ≤ good.card :=
    diamond_filter_card L U hless hmore
  have hgt : 1 < good.card := by omega
  have hwidth : low < high := by
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hli, hui⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hlj, huj⟩ := (Finset.mem_filter.mp hj).2
    by_contra! hn
    dsimp only [L, U] at hli hui hlj huj
    have himi : (roots i).im = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (roots i).im])
    have himj : (roots j).im = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (roots j).im])
    have hre : (roots i).re = (roots j).re := by
      apply (mul_left_cancel₀ hslope.ne')
      linarith [abs_nonneg (roots i).im, abs_nonneg (roots j).im]
    exact hij (hinj (Complex.ext hre (himi.trans himj.symm)))
  let c := (high + low) / (2 * slope)
  let h := (high - low) / 2
  have hc : slope * c = (high + low) / 2 := by dsimp [c]; field_simp [hslope.ne']
  have hleft : slope * c - h = low := by rw [hc]; dsimp [h]; ring
  have hright : slope * c + h = high := by rw [hc]; dsimp [h]; ring
  have hheight : h ≤ (slope + 1) * radius := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (hquota.trans_le hlow)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (hquota.trans_le hhigh)
    have hi := (Finset.mem_filter.mp hi).2
    have hj := (Finset.mem_filter.mp hj).2
    have hir := (Complex.abs_re_le_norm (roots i)).trans (hbound i)
    have hii := (Complex.abs_im_le_norm (roots i)).trans (hbound i)
    have hjr := (Complex.abs_re_le_norm (roots j)).trans (hbound j)
    have hji := (Complex.abs_im_le_norm (roots j)).trans (hbound j)
    have hlo := mul_le_mul_of_nonneg_left (abs_le.mp hir).1 hslope.le
    have hhi := mul_le_mul_of_nonneg_left (abs_le.mp hjr).2 hslope.le
    dsimp [L, U] at hi hj
    dsimp [h]
    linarith
  refine ⟨c, h, by dsimp [h]; linarith, hheight, ?_, ?_⟩
  · have heq : (univ.filter fun i => inBalancedDiamond c h slope (roots i)) = good := by
      ext i
      simp only [good, mem_filter, mem_univ, true_and]
      rw [inBalancedDiamond_iff hslope, hleft, hright]
    rwa [heq]
  · intro x t hx ht₀ ht side
    have hmul : |slope * (x - c)| < h := by
      rw [abs_mul, abs_of_pos hslope, mul_comm]
      exact (lt_div_iff₀ hslope).mp hx
    obtain ⟨hbelow, habove⟩ := abs_lt.mp hmul
    have hxmin : low < slope * x := by rw [← hleft]; linarith
    have hxmax : slope * x < high := by rw [← hright]; linarith
    cases side
    · let S := univ.filter fun i => splittingCone false x t (roots i)
      let Q := univ.filter fun i => high ≤ U i
      have hdisjoint : Disjoint S Q := by
        apply Finset.disjoint_left.mpr
        intro i hi hQi
        have hs := (Finset.mem_filter.mp hi).2
        have hU := (Finset.mem_filter.mp hQi).2
        change |(roots i).im| ≤ t * (x - (roots i).re) at hs
        have hpositive : 0 ≤ x - (roots i).re := by
          by_contra! h
          linarith [abs_nonneg (roots i).im, mul_neg_of_pos_of_neg ht₀ h]
        have hmul := mul_le_mul_of_nonneg_right ht hpositive
        dsimp [U] at hU
        linarith
      have hcard := Finset.card_le_card (show S ∪ Q ⊆ univ from Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hdisjoint, Finset.card_univ] at hcard
      change S.card ≤ Fintype.card ι - quota
      change quota ≤ Q.card at hhigh
      omega
    · let S := univ.filter fun i => splittingCone true x t (roots i)
      let Q := univ.filter fun i => L i ≤ low
      have hdisjoint : Disjoint S Q := by
        apply Finset.disjoint_left.mpr
        intro i hi hQi
        have hs := (Finset.mem_filter.mp hi).2
        have hL := (Finset.mem_filter.mp hQi).2
        change |(roots i).im| ≤ t * ((roots i).re - x) at hs
        have hpositive : 0 ≤ (roots i).re - x := by
          by_contra! h
          linarith [abs_nonneg (roots i).im, mul_neg_of_pos_of_neg ht₀ h]
        have hmul := mul_le_mul_of_nonneg_right ht hpositive
        dsimp [L] at hL
        linarith
      have hcard := Finset.card_le_card (show S ∪ Q ⊆ univ from Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hdisjoint, Finset.card_univ] at hcard
      change S.card ≤ Fintype.card ι - quota
      change quota ≤ Q.card at hlow
      omega

end PolynomialSystems
