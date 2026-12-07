import SchubertSandwich.RealAlgebraicSets.IntervalSpacing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-! # Dyadic classes of successive advances -/

namespace Sandwich

open Finset

private def scorePairs (d : ℕ) : Finset (Fin d × Fin d) :=
  ((univ : Finset (Fin d)) ×ˢ univ).filter fun p => p.1 < p.2

private theorem scorePairs_nonempty {d : ℕ} (hd : 2 ≤ d) : (scorePairs d).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_filter.mpr ⟨by simp, ?_⟩⟩
  change (0 : ℕ) < 1
  omega

private theorem scorePairs_card (d : ℕ) : (scorePairs d).card = d.choose 2 := by
  simp only [scorePairs, card_product_filter_lt, card_univ, Fintype.card_fin]

private def scoreAt {d : ℕ} (m : Fin d → ℝ) (i : Fin d) (s : ℕ) : ℝ :=
  m i + ((i.val : ℝ) + 1) * s

/-- The least absolute difference between two affine coordinate scores at a position. -/
noncomputable def minimumScoreSeparation {d : ℕ} (hd : 2 ≤ d) (m : Fin d → ℝ) (s : ℕ) : ℝ :=
  (scorePairs d).inf' (scorePairs_nonempty hd)
    fun p => |scoreAt m p.1 s - scoreAt m p.2 s|

/-- The minimum is bounded by the difference of the scores of any two distinct coordinates. -/
theorem minimumScoreSeparation_le_pair {d : ℕ} (hd : 2 ≤ d) (m : Fin d → ℝ) (s : ℕ)
    {i j : Fin d} (hij : i ≠ j) :
    minimumScoreSeparation hd m s ≤
      |(m i + ((i.val : ℝ) + 1) * s) - (m j + ((j.val : ℝ) + 1) * s)| := by
  have less {a b : Fin d} (h : a < b) :
      minimumScoreSeparation hd m s ≤ |scoreAt m a s - scoreAt m b s| := by
    have hp : (a, b) ∈ scorePairs d := mem_filter.mpr ⟨by simp, h⟩
    exact inf'_le (fun p => |scoreAt m p.1 s - scoreAt m p.2 s|) hp
  change minimumScoreSeparation hd m s ≤ |scoreAt m i s - scoreAt m j s|
  rcases lt_or_gt_of_ne hij with h | h
  · exact less h
  · rw [abs_sub_comm]
    exact less h

private theorem score_sub {d : ℕ} (m : Fin d → ℝ) (p : Fin d × Fin d) (s : ℕ) :
    scoreAt m p.2 s - scoreAt m p.1 s =
      m p.2 - m p.1 + ((p.2.val : ℝ) - p.1.val) * s := by
  unfold scoreAt
  ring

/-- Each dyadic class of successive advances contributes at most `16 * d + 1` starts
per ordered pair of coordinates. -/
theorem conditionalSequenceCount {d L N : ℕ} (hd : 2 ≤ d)
    (m : Fin d → ℝ) (s : Fin (N + 1) → ℕ) (hmono : StrictMono s)
    (hs : ∀ k, 1 ≤ s k ∧ s k ≤ L)
    (hadvance : ∀ k : Fin N, minimumScoreSeparation hd m (s k.castSucc) / (4 * (d : ℝ)) ≤
      (s k.succ : ℝ) - s k.castSucc) :
    N + 1 ≤ 1 + d.choose 2 * (16 * d + 1) * (1 + Nat.log 2 L) := by
  classical
  let advance (k : Fin N) := s k.succ - s k.castSucc
  have hpos (k : Fin N) : 0 < advance k :=
    Nat.sub_pos_of_lt (hmono (Fin.castSucc_lt_succ : k.castSucc < k.succ))
  have hcast (k : Fin N) :
      (advance k : ℝ) = (s k.succ : ℝ) - s k.castSucc :=
    Nat.cast_sub (hmono.monotone (Fin.castSucc_lt_succ : k.castSucc < k.succ).le)
  let keys := (range (Nat.log 2 L + 1)) ×ˢ scorePairs d
  let block (key : ℕ × (Fin d × Fin d)) : Finset (Fin N) := univ.filter fun k =>
    2 ^ key.1 ≤ advance k ∧ advance k < 2 ^ (key.1 + 1) ∧
      |scoreAt m key.2.1 (s k.castSucc) - scoreAt m key.2.2 (s k.castSucc)| ≤
        4 * (d : ℝ) * (advance k : ℝ)
  have cover : (univ : Finset (Fin N)) ⊆ keys.biUnion block := by
    intro k _
    let e := Nat.log 2 (advance k)
    have hlen : advance k ≤ L := (Nat.sub_le _ _).trans (hs k.succ).2
    have he : e < Nat.log 2 L + 1 := Nat.lt_succ_of_le (Nat.log_mono_right hlen)
    obtain ⟨p, hp, hmin⟩ := Finset.exists_mem_eq_inf' (scorePairs_nonempty hd)
      (fun p => |scoreAt m p.1 (s k.castSucc) - scoreAt m p.2 (s k.castSucc)|)
    refine mem_biUnion.mpr ⟨(e, p), mem_product.mpr ⟨mem_range.mpr he, hp⟩,
      mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    refine ⟨Nat.pow_log_le_self _ (hpos k).ne', Nat.lt_pow_succ_log_self (by decide) _, ?_⟩
    have hh := (div_le_iff₀ (by positivity : 0 < 4 * (d : ℝ))).mp (hadvance k)
    rw [minimumScoreSeparation, hmin, ← hcast k] at hh
    simpa only [mul_comm (advance k : ℝ)] using hh
  have blockCard (key : ℕ × (Fin d × Fin d)) (hkey : key ∈ keys) :
      (block key).card ≤ 16 * d + 1 := by
    let ρ : ℝ := 2 ^ key.1
    let p := key.2
    let slope : ℝ := p.2.val - (p.1.val : ℝ)
    have hp : p.1 < p.2 := by
      simpa only [p, scorePairs, mem_filter, mem_product, mem_univ, and_self, true_and] using
        (mem_product.mp hkey).2
    have hslope : 1 ≤ slope := by
      have hval : p.1.val + 1 ≤ p.2.val := hp
      change 1 ≤ (p.2.val : ℝ) - p.1.val
      have hvalR : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast hval
      linarith
    have hslopePos : 0 < slope := by linarith
    let left := (m p.1 - m p.2 - 8 * (d : ℝ) * ρ) / slope
    let right := (m p.1 - m p.2 + 8 * (d : ℝ) * ρ) / slope
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    let positions := (block key).image fun k => (s k.castSucc : ℝ)
    have hinj : Function.Injective (fun k : Fin N => (s k.castSucc : ℝ)) := by
      intro i j hij
      exact Fin.castSucc_injective _ (hmono.injective (Nat.cast_injective hij))
    have hwidth : right - left ≤ ((16 * d : ℕ) : ℝ) * ρ := by
      have heq : right - left = (16 * (d : ℝ) * ρ) / slope := by
        dsimp only [right, left]
        ring
      rw [heq]
      push_cast
      exact div_le_self (by positivity) hslope
    have hbound (x : ℝ) (hx : x ∈ positions) : left ≤ x ∧ x ≤ right := by
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      obtain ⟨_, hupper, hdiff⟩ := (mem_filter.mp hk).2
      have hupperR : (advance k : ℝ) < 2 * ρ := by
        dsimp only [ρ]
        rw [mul_comm, ← pow_succ]
        exact_mod_cast hupper
      rw [abs_sub_comm, score_sub] at hdiff
      have h := (abs_le.mp hdiff)
      show left ≤ (s k.castSucc : ℝ) ∧ (s k.castSucc : ℝ) ≤ right
      dsimp only [left, right]
      rw [div_le_iff₀ hslopePos, le_div_iff₀ hslopePos]
      change -(4 * (d : ℝ) * advance k) ≤
        m p.2 - m p.1 + slope * (s k.castSucc : ℝ) ∧
        m p.2 - m p.1 + slope * (s k.castSucc : ℝ) ≤ 4 * (d : ℝ) * advance k at h
      have hsmall := mul_lt_mul_of_pos_left hupperR (by positivity : 0 < 4 * (d : ℝ))
      constructor <;> linarith
    have hsep (x : ℝ) (hx : x ∈ positions) (y : ℝ) (hy : y ∈ positions) (hxy : x < y) :
        ρ ≤ y - x := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      have hij : i.castSucc < j.castSucc := hmono.lt_iff_lt.mp (by exact_mod_cast hxy)
      have hnext : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        have hh : i.val < j.val := hij
        omega
      have hlow : ρ ≤ (advance i : ℝ) := by
        dsimp only [ρ]
        exact_mod_cast (mem_filter.mp hi).2.1
      rw [hcast i] at hlow
      exact hlow.trans (sub_le_sub_right (by exact_mod_cast hmono.monotone hnext) _)
    have h := RealAlgebraicSets.card_le_of_interval_spacing hρ hwidth hbound hsep
    rw [show positions.card = (block key).card from card_image_of_injective _ hinj] at h
    exact h
  have htotal := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ blockCard)
  rw [card_univ, Fintype.card_fin] at htotal
  have hkeys : keys.card = (Nat.log 2 L + 1) * d.choose 2 := by
    simp only [keys, card_product, card_range, scorePairs_card]
  rw [hkeys] at htotal
  calc
    N + 1 ≤ ((Nat.log 2 L + 1) * d.choose 2) * (16 * d + 1) + 1 :=
      Nat.add_le_add_right htotal 1
    _ = _ := by ring

end Sandwich
