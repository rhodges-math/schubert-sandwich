import SchubertSandwich.Paper.ConditionalShiftIntervals
import SchubertSandwich.Paper.ConditionalTargetDigits
import Mathlib.Analysis.Normed.Group.Constructions

/-! # Cube labels and lifted representatives for translated intervals -/

noncomputable section

namespace Sandwich

/-- One shift address followed by one interval address for each coordinate. -/
structure ShiftedCubeIndex (d p m : ℕ) where
  /-- Index of the common grid translation. -/
  shift : Fin m
  /-- The interval indices in the unshifted subdivision. -/
  intervals : Fin d → Fin (2 ^ p)

/-- The left corner uses the translated real intervals, including those crossing an angle seam. -/
def ShiftedCubeIndex.left {d p m : ℕ} (Q : ShiftedCubeIndex d p m) (i : Fin d) : ℝ :=
  shiftedIntervalLeft (targetRadix p) m Q.shift.val (Q.intervals i).val

/-- The center is half a mesh width beyond each left endpoint. -/
def ShiftedCubeIndex.center {d p m : ℕ} (Q : ShiftedCubeIndex d p m) : Fin d → ℝ :=
  fun i => Q.left i + targetRadix p / 2

/-- The retained radial intervals stay in the parameter interval. -/
def ShiftedCubeIndex.RadialsFit {d p m : ℕ} (Q : ShiftedCubeIndex d p m) (radials : ℕ) : Prop :=
  ∀ i : Fin d, i.val < radials → 0 ≤ Q.left i ∧ Q.left i + targetRadix p ≤ 1

/-- The coordinate-wise margin in the canonical lifted cube. -/
def ShiftedCubeIndex.Inside {d p m : ℕ} (Q : ShiftedCubeIndex d p m) (margin : ℝ)
    (x : Fin d → ℝ) : Prop :=
  ∀ i, shiftedIntervalInterior (targetRadix p) m Q.shift.val (Q.intervals i).val margin (x i)

/-- The margin test is the corresponding open maximum-norm ball. -/
theorem ShiftedCubeIndex.inside_iff_norm {d p m : ℕ} (Q : ShiftedCubeIndex d p m)
    {margin : ℝ} (hmargin : margin < targetRadix p / 2) (x : Fin d → ℝ) :
    Q.Inside margin x ↔ ‖x - Q.center‖ < targetRadix p / 2 - margin := by
  rw [pi_norm_lt_iff (sub_pos.mpr hmargin)]
  unfold ShiftedCubeIndex.Inside
  apply forall_congr'
  intro i
  change Q.left i + margin < x i ∧ x i < Q.left i + targetRadix p - margin ↔
    ‖x i - (Q.left i + targetRadix p / 2)‖ < targetRadix p / 2 - margin
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩

/-- A point in the closed lifted cube has a valid radial representative. -/
theorem ShiftedCubeIndex.radial_mem {d p m r : ℕ} (Q : ShiftedCubeIndex d p m)
    (hQ : Q.RadialsFit r) {x : Fin d → ℝ} (hx : ‖x - Q.center‖ ≤ targetRadix p / 2)
    (i : Fin d) (hi : i.val < r) : x i ∈ Set.Icc 0 1 := by
  have hr : 0 ≤ targetRadix p / 2 := div_nonneg (targetRadix_pos p).le (by norm_num)
  have hi' := (pi_norm_le_iff_of_nonneg hr).mp hx i
  have ⟨hl, hu⟩ := hQ i hi
  change ‖x i - (Q.left i + targetRadix p / 2)‖ ≤ targetRadix p / 2 at hi'
  rw [Real.norm_eq_abs, abs_le] at hi'
  exact ⟨by linarith only [hl, hi'.1], by linarith only [hu, hi'.2]⟩

/-- Reduce an integer interval index modulo the number of intervals in a period. -/
def shiftedIndexMod (p : ℕ) (j : ℤ) : Fin (2 ^ p) := by
  refine ⟨(j % (2 : ℤ) ^ p).toNat, ?_⟩
  have hm : 0 < (2 : ℤ) ^ p := by positivity
  have hn : 0 ≤ j % (2 : ℤ) ^ p := Int.emod_nonneg _ hm.ne'
  have h := Int.emod_lt_of_pos j hm
  rw [← Int.toNat_of_nonneg hn] at h
  exact_mod_cast h

/-- The canonical interval label has the signed Euclidean remainder as its value. -/
theorem shiftedIndexMod_cast (p : ℕ) (j : ℤ) :
    ((shiftedIndexMod p j).val : ℤ) = j % (2 : ℤ) ^ p :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

private theorem pow_mul_targetRadix (p : ℕ) : (2 : ℝ) ^ p * targetRadix p = 1 := by
  rw [targetRadix, mul_inv_cancel₀ (by positivity)]

/-- Locate a point in the shift and use the interval label modulo one period. -/
def shiftedCubeAt {d m : ℕ} (p : ℕ) (k : Fin m) (x : Fin d → ℝ) :
    ShiftedCubeIndex d p m :=
  ⟨k, fun i => shiftedIndexMod p (shiftedIntervalIndex (targetRadix p) m k.val (x i))⟩

/-- Adjust a point to the real representatives of its located cube. -/
def shiftedCubeAtLift {d m : ℕ} (p : ℕ) (k : Fin m) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => x i - (((shiftedIntervalIndex (targetRadix p) m k.val (x i) / (2 : ℤ) ^ p) : ℤ) : ℝ)

private theorem shiftedIntervalLeft_mod {m : ℕ} (p : ℕ) (k : Fin m) (j : ℤ) :
    shiftedIntervalLeft (targetRadix p) m k.val (shiftedIndexMod p j).val +
      (((j / (2 : ℤ) ^ p) : ℤ) : ℝ) = shiftedIntervalLeft (targetRadix p) m k.val j := by
  have hj := congrArg (fun z : ℤ => (z : ℝ)) (Int.emod_add_mul_ediv j ((2 : ℤ) ^ p))
  push_cast at hj
  unfold shiftedIntervalLeft
  rw [shiftedIndexMod_cast]
  let h := targetRadix p
  let T := (((j / (2 : ℤ) ^ p) : ℤ) : ℝ)
  change (((j % (2 : ℤ) ^ p : ℤ) : ℝ) + (k.val : ℝ) / m) * h + T =
    ((j : ℝ) + (k.val : ℝ) / m) * h
  have hT : (2 : ℝ) ^ p * T * h = T := by
    rw [mul_right_comm, pow_mul_targetRadix, one_mul]
  rw [← hT, ← add_mul]
  congr 1
  linarith only [hj]

/-- The margin measured in the located cube is preserved when renormalizing the lift. -/
theorem shiftedCubeAt_inside_iff {d p m : ℕ} (k : Fin m)
    (x : Fin d → ℝ) (margin : ℝ) :
    (shiftedCubeAt p k x).Inside margin (shiftedCubeAtLift p k x) ↔
      ∀ i, shiftedIntervalInterior (targetRadix p) m k.val
        (shiftedIntervalIndex (targetRadix p) m k.val (x i)) margin (x i) := by
  unfold ShiftedCubeIndex.Inside
  apply forall_congr'
  intro i
  simp only [shiftedIntervalInterior, shiftedCubeAt, shiftedCubeAtLift]
  have he := shiftedIntervalLeft_mod p k (shiftedIntervalIndex (targetRadix p) m k.val (x i))
  constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith only [hl, he], by linarith only [hu, he]⟩

/-- The location of a point in a translated grid is unchanged by integral translations. -/
theorem shiftedCubeAt_add_integer {d m : ℕ} (p : ℕ) (k : Fin m) (x : Fin d → ℝ)
    (s : Fin d → ℤ) :
    shiftedCubeAt p k (x + fun i => (s i : ℝ)) = shiftedCubeAt p k x := by
  suffices (fun i => shiftedIndexMod p
      (shiftedIntervalIndex (targetRadix p) m k.val ((x + fun i => (s i : ℝ)) i))) =
      (fun i => shiftedIndexMod p (shiftedIntervalIndex (targetRadix p) m k.val (x i))) by
    unfold shiftedCubeAt
    rw [this]
  funext i
  have hs : (((s i * (2 : ℤ) ^ p : ℤ) : ℝ)) * targetRadix p = (s i : ℝ) := by
    push_cast
    rw [mul_assoc, pow_mul_targetRadix, mul_one]
  rw [Pi.add_apply, ← hs, shiftedIntervalIndex_translate (targetRadix_pos p)]
  apply Fin.ext
  dsimp only [shiftedIndexMod]
  rw [Int.add_mul_emod_self_right]

/-- A perturbation by at most `err` loses at most `err` from each strict face margin. -/
theorem ShiftedCubeIndex.inside_of_norm_sub_le {d p m : ℕ} (Q : ShiftedCubeIndex d p m)
    {margin err : ℝ} {x y : Fin d → ℝ} (hx : Q.Inside (margin + err) x)
    (hxy : ‖y - x‖ ≤ err) : Q.Inside margin y := by
  intro i
  have he : 0 ≤ err := (norm_nonneg _).trans hxy
  have hi := (pi_norm_le_iff_of_nonneg he).mp hxy i
  change ‖y i - x i‖ ≤ err at hi
  rw [Real.norm_eq_abs, abs_le] at hi
  have ⟨hl, hu⟩ := hx i
  exact ⟨by linarith only [hl, hi.1], by linarith only [hu, hi.2]⟩

/-- Locating an interior point, even from a different integer translate of its lift,
recovers its cube label and its representative in that cube. -/
theorem shiftedCubeAt_of_inside {d p m : ℕ} (Q : ShiftedCubeIndex d p m)
    (x : Fin d → ℝ) {margin : ℝ} (hmargin : 0 ≤ margin) (hx : Q.Inside margin x)
    (s : Fin d → ℤ) :
    shiftedCubeAt p Q.shift (x + fun i => (s i : ℝ)) = Q ∧
      shiftedCubeAtLift p Q.shift (x + fun i => (s i : ℝ)) = x := by
  have hindex (i : Fin d) :
      shiftedIntervalIndex (targetRadix p) m Q.shift.val (x i) = (Q.intervals i).val := by
    rw [shiftedIntervalIndex_eq_iff (targetRadix_pos p)]
    have ⟨hl, hu⟩ := hx i
    exact ⟨by linarith only [hl, hmargin], by linarith only [hu, hmargin]⟩
  have hrange (i : Fin d) : ((Q.intervals i).val : ℤ) < (2 : ℤ) ^ p := by
    exact_mod_cast (Q.intervals i).isLt
  constructor
  · rw [shiftedCubeAt_add_integer]
    have he : (fun i => shiftedIndexMod p
        (shiftedIntervalIndex (targetRadix p) m Q.shift.val (x i))) = Q.intervals := by
      funext i
      apply Fin.ext
      dsimp only [shiftedIndexMod]
      rw [hindex i, Int.emod_eq_of_lt (Int.natCast_nonneg _) (hrange i), Int.toNat_natCast]
    unfold shiftedCubeAt
    rw [he]
  · funext i
    have hs : (((s i * (2 : ℤ) ^ p : ℤ) : ℝ)) * targetRadix p = (s i : ℝ) := by
      push_cast
      rw [mul_assoc, pow_mul_targetRadix, mul_one]
    simp only [shiftedCubeAtLift, Pi.add_apply]
    rw [show shiftedIntervalIndex (targetRadix p) m Q.shift.val (x i + (s i : ℝ)) =
        (Q.intervals i).val + s i * (2 : ℤ) ^ p by
      rw [← hs, shiftedIntervalIndex_translate (targetRadix_pos p), hindex]]
    rw [Int.add_mul_ediv_right _ _ (by positivity : (2 : ℤ) ^ p ≠ 0),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (hrange i), zero_add, add_sub_cancel_right]

private theorem shiftedIntervalIndex_radial_range {p m : ℕ} (k : Fin m) (j : ℤ)
    (hf : 0 ≤ shiftedIntervalLeft (targetRadix p) m k.val j ∧
      shiftedIntervalLeft (targetRadix p) m k.val j + targetRadix p ≤ 1) :
    0 ≤ j ∧ j < (2 : ℤ) ^ p := by
  have hh := targetRadix_pos p
  have hm : 0 < (m : ℝ) := by exact_mod_cast k.pos
  have hk : (k.val : ℝ) / m < 1 := (div_lt_one hm).mpr (by exact_mod_cast k.isLt)
  have hnonneg : 0 ≤ (k.val : ℝ) / m := by positivity
  obtain ⟨hl, hu⟩ := hf
  unfold shiftedIntervalLeft at hl hu
  constructor
  · by_contra hn
    have hj : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have hbad : (j : ℝ) + (k.val : ℝ) / m < 0 := by linarith only [hj, hk]
    exact (not_lt_of_ge hl) (mul_neg_of_neg_of_pos hbad hh)
  · by_contra hn
    have hj : (2 : ℝ) ^ p ≤ (j : ℝ) := by exact_mod_cast (le_of_not_gt hn)
    have hc := mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg hj hnonneg) hh.le
    rw [pow_mul_targetRadix] at hc
    linarith only [hc, hu, hh]

/-- The raw radial interval fits before reducing integer indices modulo the angular period. -/
def ShiftedRawRadialsFit {d p m : ℕ} (k : Fin m) (r : ℕ) (x : Fin d → ℝ) : Prop :=
  ∀ i, i.val < r →
    let left := shiftedIntervalLeft (targetRadix p) m k.val
      (shiftedIntervalIndex (targetRadix p) m k.val (x i))
    0 ≤ left ∧ left + targetRadix p ≤ 1

/-- A regular preimage with a one-mesh radial margin has a cube at every shift. -/
theorem shiftedRawRadialsFit_of_margin {d p m r : ℕ} (k : Fin m) (x : Fin d → ℝ)
    (h : ∀ i, i.val < r → targetRadix p < x i ∧ x i < 1 - targetRadix p) :
    ShiftedRawRadialsFit (p := p) k r x :=
  fun i hi => shiftedInterval_radial_bounds (targetRadix_pos p) m k.val (h i hi).1 (h i hi).2

/-- When the raw radial intervals fit, location preserves the radial coordinates. -/
theorem shiftedCubeAt_radial_of_fit {d p m r : ℕ} (k : Fin m) (x : Fin d → ℝ)
    (h : ShiftedRawRadialsFit (p := p) k r x) :
    (shiftedCubeAt p k x).RadialsFit r ∧ ∀ i, i.val < r → shiftedCubeAtLift p k x i = x i := by
  have hj (i : Fin d) (hi : i.val < r) :=
    shiftedIntervalIndex_radial_range k _ (h i hi)
  constructor
  · intro i hi
    unfold ShiftedCubeIndex.left
    simp only [shiftedCubeAt, shiftedIndexMod_cast, Int.emod_eq_of_lt (hj i hi).1 (hj i hi).2]
    exact h i hi
  · intro i hi
    simp only [shiftedCubeAtLift, Int.ediv_eq_zero_of_lt (hj i hi).1 (hj i hi).2,
      Int.cast_zero, sub_zero]

end Sandwich
