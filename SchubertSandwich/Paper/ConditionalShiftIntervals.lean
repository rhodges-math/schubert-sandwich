import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Locate coordinates in the translated subdivisions -/

noncomputable section

namespace Sandwich

/-- The left endpoint in a real lift of shift `k`. -/
def shiftedIntervalLeft (h : ℝ) (m k : ℕ) (index : ℤ) : ℝ :=
  ((index : ℝ) + (k : ℝ) / m) * h

/-- The interval holding a coordinate, with shared endpoints assigned to the right. -/
def shiftedIntervalIndex (h : ℝ) (m k : ℕ) (x : ℝ) : ℤ :=
  ⌊x / h - (k : ℝ) / m⌋

/-- A coordinate is inside an interval by more than the given margin on both sides. -/
def shiftedIntervalInterior (h : ℝ) (m k : ℕ) (index : ℤ) (margin x : ℝ) : Prop :=
  shiftedIntervalLeft h m k index + margin < x ∧
    x < shiftedIntervalLeft h m k index + h - margin

/-- The right endpoint is the next interval's left endpoint. -/
theorem shiftedIntervalLeft_succ (h : ℝ) (m k : ℕ) (index : ℤ) :
    shiftedIntervalLeft h m k (index + 1) = shiftedIntervalLeft h m k index + h := by
  simp only [shiftedIntervalLeft, Int.cast_add, Int.cast_one]
  ring

/-- The floor formula identifies exactly the half-open interval containing the coordinate. -/
theorem shiftedIntervalIndex_eq_iff {h : ℝ} (hh : 0 < h) (m k : ℕ) (x : ℝ) (index : ℤ) :
    shiftedIntervalIndex h m k x = index ↔
      shiftedIntervalLeft h m k index ≤ x ∧ x < shiftedIntervalLeft h m k index + h := by
  rw [shiftedIntervalIndex, Int.floor_eq_iff]
  simp only [shiftedIntervalLeft]
  constructor
  · rintro ⟨hl, hu⟩
    have hleft : (index : ℝ) + (k : ℝ) / m ≤ x / h := by linarith
    have hright : x / h < (index : ℝ) + (k : ℝ) / m + 1 := by linarith
    exact ⟨(le_div_iff₀ hh).mp hleft, by linarith only [(div_lt_iff₀ hh).mp hright]⟩
  · rintro ⟨hl, hu⟩
    have hleft := (le_div_iff₀ hh).mpr hl
    have hright : x < ((index : ℝ) + (k : ℝ) / m + 1) * h := by linarith only [hu]
    exact ⟨by linarith only [hleft], by linarith only [(div_lt_iff₀ hh).mpr hright]⟩

/-- The located interval has its left endpoint at or below the coordinate
and its right endpoint strictly above it. -/
theorem shiftedIntervalIndex_bounds {h : ℝ} (hh : 0 < h) (m k : ℕ) (x : ℝ) :
    let j := shiftedIntervalIndex h m k x
    shiftedIntervalLeft h m k j ≤ x ∧ x < shiftedIntervalLeft h m k j + h :=
  (shiftedIntervalIndex_eq_iff hh m k x _).mp rfl

/-- An integral translation in units of the mesh translates the located index by that integer. -/
theorem shiftedIntervalIndex_translate {h : ℝ} (hh : 0 < h) (m k : ℕ) (x : ℝ) (v : ℤ) :
    shiftedIntervalIndex h m k (x + (v : ℝ) * h) = shiftedIntervalIndex h m k x + v := by
  have hs : (x + (v : ℝ) * h) / h - (k : ℝ) / m =
      (x / h - (k : ℝ) / m) + v := by
    rw [add_div, mul_div_cancel_right₀ _ hh.ne']
    ring
  simp only [shiftedIntervalIndex, hs, Int.floor_add_intCast]

/-- The distance margin used to distinguish the shifted certificates. -/
def shiftedGridMargin (h : ℝ) (m : ℕ) : ℝ := h / (16 * m)

private theorem shiftedIntervalLeft_scaled {m : ℕ} (hm : 0 < m) (h : ℝ)
    (k : Fin m) (index : ℤ) :
    shiftedIntervalLeft h m k.val index * m =
      h * (((index * (m : ℤ) + (k.val : ℤ) : ℤ) : ℝ)) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  push_cast
  unfold shiftedIntervalLeft
  field_simp

private theorem near_shift_endpoint_unique {h x : ℝ} (hh : 0 < h) {m : ℕ}
    (a b : Fin m) (i j : ℤ)
    (ha : |x - shiftedIntervalLeft h m a.val i| ≤ 4 * shiftedGridMargin h m)
    (hb : |x - shiftedIntervalLeft h m b.val j| ≤ 4 * shiftedGridMargin h m) : a = b := by
  have hm : 0 < m := a.pos
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let L := shiftedIntervalLeft h m a.val i
  let R := shiftedIntervalLeft h m b.val j
  let u : ℤ := i * (m : ℤ) + (a.val : ℤ)
  let v : ℤ := j * (m : ℤ) + (b.val : ℤ)
  have hL : L * m = h * (u : ℝ) := shiftedIntervalLeft_scaled hm h a i
  have hR : R * m = h * (v : ℝ) := shiftedIntervalLeft_scaled hm h b j
  have hdist : |L - R| ≤ 8 * shiftedGridMargin h m := by
    rw [show L - R = (L - x) + (x - R) by ring]
    have hleft : |L - x| ≤ 4 * shiftedGridMargin h m := by rwa [abs_sub_comm]
    linarith only [abs_add_le (L - x) (x - R), hleft, hb]
  have hmul : h * ((u : ℝ) - v) = (L - R) * m := by
    rw [mul_sub, sub_mul, hL, hR]
  have hsmall : 8 * shiftedGridMargin h m * m = h / 2 := by
    unfold shiftedGridMargin
    field_simp
    ring
  have hgap : |(u : ℝ) - v| < 1 := by
    apply (mul_lt_mul_iff_right₀ hh).mp
    calc
      h * |(u : ℝ) - v| = |h * ((u : ℝ) - v)| := by rw [abs_mul, abs_of_pos hh]
      _ = |L - R| * m := by rw [hmul, abs_mul, abs_of_pos hm']
      _ ≤ 8 * shiftedGridMargin h m * m := mul_le_mul_of_nonneg_right hdist hm'.le
      _ < h * 1 := by rw [hsmall]; linarith
  have hz : |u - v| < 1 := by exact_mod_cast hgap
  have huv : u = v := by rw [abs_lt] at hz; omega
  have ha' : (a.val : ℤ) < m := by exact_mod_cast a.isLt
  have hb' : (b.val : ℤ) < m := by exact_mod_cast b.isLt
  have hmod := congrArg (fun z : ℤ => z % (m : ℤ)) huv
  simp only [u, v, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) ha',
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hb'] at hmod
  exact Fin.ext (by exact_mod_cast hmod)

/-- When there are more shifts than coordinates, one shift keeps every coordinate
strictly farther than four margins from both endpoints of its interval. -/
theorem exists_shiftedIntervalInterior {d m : ℕ} (hd : d < m) {h : ℝ} (hh : 0 < h)
    (x : Fin d → ℝ) :
    ∃ k : Fin m, ∀ i, shiftedIntervalInterior h m k.val
      (shiftedIntervalIndex h m k.val (x i)) (4 * shiftedGridMargin h m) (x i) := by
  classical
  by_contra hn
  have exclude (k : Fin m) : ∃ i : Fin d, ∃ j : ℤ,
      |x i - shiftedIntervalLeft h m k.val j| ≤ 4 * shiftedGridMargin h m := by
    obtain ⟨i, hi⟩ := not_forall.mp (not_exists.mp hn k)
    let j := shiftedIntervalIndex h m k.val (x i)
    change ¬ shiftedIntervalInterior h m k.val j (4 * shiftedGridMargin h m) (x i) at hi
    rcases not_and_or.mp hi with hl | hu
    · refine ⟨i, j, ?_⟩
      have hleft := (shiftedIntervalIndex_bounds hh m k.val (x i)).1
      rw [abs_of_nonneg (sub_nonneg.mpr hleft)]
      exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using le_of_not_gt hl)
    · refine ⟨i, j + 1, ?_⟩
      have hright := (shiftedIntervalIndex_bounds hh m k.val (x i)).2
      rw [shiftedIntervalLeft_succ, abs_of_nonpos (sub_nonpos.mpr hright.le)]
      linarith only [le_of_not_gt hu]
  choose coordinate endpoint hexclude using exclude
  have hinj : Function.Injective coordinate := by
    intro a b heq
    apply near_shift_endpoint_unique hh a b (endpoint a) (endpoint b) (hexclude a)
    rw [heq]
    exact hexclude b
  have hcard := Fintype.card_le_of_injective coordinate hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- A coordinate farther than one mesh width from both radial boundary faces
belongs to a translated interval that was kept. -/
theorem shiftedInterval_radial_bounds {h x : ℝ} (hh : 0 < h) (m k : ℕ)
    (hzero : h < x) (hone : x < 1 - h) :
    let left := shiftedIntervalLeft h m k (shiftedIntervalIndex h m k x)
    0 ≤ left ∧ left + h ≤ 1 := by
  have ⟨hl, hu⟩ := shiftedIntervalIndex_bounds hh m k x
  exact ⟨by linarith, by linarith⟩

end Sandwich
