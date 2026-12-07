import SchubertSandwich.Paper.GridRoundingFP
import SchubertSandwich.Encodings.WordWidths
import SchubertSandwich.LinearProgramming.Words.Bounds
import Mathlib.Tactic.FieldSimp

/-! # Integer grid calculations for a homogeneous slab row

The residual row acts on the common-denominator target numerators. The sign at the
pivot selects the lower endpoint, and the denominator of the scaled division is
the positive grid step times the absolute pivot entry.
-/

namespace Sandwich

open Complexity LinearProgramming

/-- The numerator of the scaled lower pivot endpoint after subtracting the grid base. -/
def pivotGridNumerator (base center slope lower upper rest : ℤ) : ℤ :=
  (center - base) * |slope| + if slope < 0 then rest - upper else lower - rest

/-- The denominator of the scaled pivot endpoint in grid units. -/
def pivotGridDenominator (step slope : ℤ) : ℤ := step * |slope|

/-- The row sign chooses the lower intersection of the affine row with a coordinate line. -/
theorem pivotGridFraction (base center slope lower upper rest : ℤ) {step : ℕ}
    (hstep : 0 < step) (hslope : slope ≠ 0) (horder : lower ≤ upper) :
    (pivotGridNumerator base center slope lower upper rest : ℚ) /
      (pivotGridDenominator step slope : ℚ) =
      (min ((center : ℚ) + ((lower : ℚ) - rest) / slope)
        ((center : ℚ) + ((upper : ℚ) - rest) / slope) - base) / step := by
  have hsq : (slope : ℚ) ≠ 0 := by exact_mod_cast hslope
  have htq : (step : ℚ) ≠ 0 := by exact_mod_cast hstep.ne'
  have hord : (lower : ℚ) ≤ (upper : ℚ) := by exact_mod_cast horder
  by_cases hneg : slope < 0
  · have ha : (slope : ℚ) < 0 := by exact_mod_cast hneg
    have hm : (center : ℚ) + ((upper : ℚ) - rest) / slope ≤
        center + ((lower : ℚ) - rest) / slope := by
      apply add_le_add_right
      rw [le_div_iff_of_neg ha, div_mul_cancel₀ _ hsq]
      exact sub_le_sub_right hord _
    rw [pivotGridNumerator, pivotGridDenominator, ite_eq_left hneg, abs_of_neg hneg,
      min_eq_right hm]
    push_cast
    field_simp
    ring
  · have hp : 0 < slope := lt_of_le_of_ne (le_of_not_gt hneg) hslope.symm
    have ha : (0 : ℚ) < slope := by exact_mod_cast hp
    have hm : (center : ℚ) + ((lower : ℚ) - rest) / slope ≤
        center + ((upper : ℚ) - rest) / slope := by
      apply add_le_add_right
      rw [le_div_iff₀ ha, div_mul_cancel₀ _ hsq]
      exact sub_le_sub_right hord _
    rw [pivotGridNumerator, pivotGridDenominator, ite_eq_right hneg, abs_of_pos hp,
      min_eq_left hm]
    push_cast
    field_simp
    ring

/-- The integer pivot division gives the first grid index for the exact rational lower bound. -/
theorem pivotGridCeil_eq (base center slope lower upper rest : ℤ) {step : ℕ}
    (hstep : 0 < step) (hslope : slope ≠ 0) (horder : lower ≤ upper) :
    gridCeilQuotient (pivotGridNumerator base center slope lower upper rest)
      (pivotGridDenominator step slope) =
      (firstGridIndex (base : ℚ) (step : ℚ)
        (min ((center : ℚ) + ((lower : ℚ) - rest) / slope)
          ((center : ℚ) + ((upper : ℚ) - rest) / slope)) : ℤ) := by
  have hd : 0 < step * slope.natAbs := Nat.mul_pos hstep (Int.natAbs_pos.mpr hslope)
  have hc : pivotGridDenominator step slope = ((step * slope.natAbs : ℕ) : ℤ) := by
    simp only [pivotGridDenominator, Nat.cast_mul, Int.natCast_natAbs]
  rw [hc, gridCeilQuotient_eq hd, firstGridIndex]
  have h := pivotGridFraction base center slope lower upper rest hstep hslope horder
  rw [hc, Int.cast_natCast] at h
  rw [h]

/-- The numerator uses a single polynomial-time branch on the pivot sign. -/
theorem pivotGridNumerator_wordFn {W : List Bool → ℕ}
    {b f a lo hi r : List Bool → ℤ}
    (hb : WordFn W b) (hf : WordFn W f) (ha : WordFn W a) (hlo : WordFn W lo)
    (hhi : WordFn W hi) (hr : WordFn W r) (hfit : ∀ x, Fits (W x) (a x)) :
    WordFn W fun x => pivotGridNumerator (b x) (f x) (a x) (lo x) (hi x) (r x) :=
  ((hf.sub hb).mul (ha.abs hfit)).add
    (WordFn.ite (FPPred.neg_of_wordFn ha hfit) (hr.sub hhi) (hlo.sub hr))

/-- The pivot denominator is a polynomial-time product of the spacing and the absolute entry. -/
theorem pivotGridDenominator_wordFn {W : List Bool → ℕ} {step a : List Bool → ℤ}
    (hstep : WordFn W step) (ha : WordFn W a) (hfit : ∀ x, Fits (W x) (a x)) :
    WordFn W fun x => pivotGridDenominator (step x) (a x) :=
  hstep.mul (ha.abs hfit)

/-- The integer used before clipped division has the sum of both magnitude budgets. -/
theorem abs_gridCeilNumerator_le {a b : ℤ} {u v : ℕ}
    (ha : |a| ≤ (2 : ℤ) ^ u) (hb : |b| ≤ (2 : ℤ) ^ v) :
    |max a 0 + b - 1| ≤ (2 : ℤ) ^ (u + v + 2) := by
  have hm : |max a 0| ≤ (2 : ℤ) ^ u := by
    by_cases h : a < 0
    · rw [max_eq_right h.le, abs_zero]
      positivity
    · rwa [max_eq_left (le_of_not_gt h)]
  have h := abs_sub_le_two_pow (abs_add_le_two_pow hm hb) (by norm_num : |(1 : ℤ)| ≤ 2 ^ 0)
  simpa only [show u + v + 1 + 0 + 1 = u + v + 2 by omega] using h

/-- Truncated division preserves the magnitude bound on the before-division numerator. -/
theorem abs_gridCeilQuotient_le {a b : ℤ} {u v : ℕ}
    (ha : |a| ≤ (2 : ℤ) ^ u) (hb : |b| ≤ (2 : ℤ) ^ v) :
    |gridCeilQuotient a b| ≤ (2 : ℤ) ^ (u + v + 2) := by
  unfold gridCeilQuotient
  have h := Int.natAbs_tdiv_le_natAbs (max a 0 + b - 1) b
  have hcast : |(max a 0 + b - 1).tdiv b| ≤ |max a 0 + b - 1| := by
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr h)
  exact hcast.trans (abs_gridCeilNumerator_le ha hb)

/-- The selected lower-endpoint numerator has a common bound for both pivot signs. -/
theorem abs_pivotGridNumerator_le {b f a lower upper rest : ℤ} {e r : ℕ}
    (hb : |b| ≤ (2 : ℤ) ^ e) (hf : |f| ≤ (2 : ℤ) ^ e) (ha : |a| ≤ (2 : ℤ) ^ e)
    (hlo : |lower| ≤ (2 : ℤ) ^ e) (hhi : |upper| ≤ (2 : ℤ) ^ e)
    (hr : |rest| ≤ (2 : ℤ) ^ r) :
    |pivotGridNumerator b f a lower upper rest| ≤ (2 : ℤ) ^ (4 * e + r + 3) := by
  have hbase := abs_mul_le_two_pow (abs_sub_le_two_pow hf hb) (abs_abs_le_two_pow ha)
  unfold pivotGridNumerator
  split_ifs
  · simpa only [show e + e + 1 + e + (r + e + 1) + 1 = 4 * e + r + 3 by omega]
      using abs_add_le_two_pow hbase (abs_sub_le_two_pow hr hhi)
  · simpa only [show e + e + 1 + e + (e + r + 1) + 1 = 4 * e + r + 3 by omega]
      using abs_add_le_two_pow hbase (abs_sub_le_two_pow hlo hr)

end Sandwich
