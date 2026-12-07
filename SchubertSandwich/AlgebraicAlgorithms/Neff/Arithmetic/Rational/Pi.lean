
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A rational normalization constant for the contour moments -/

namespace PolynomialSystems

open Finset
open scoped BigOperators

private noncomputable def arctanTerm (x : ℝ) (j : ℕ) : ℝ :=
  (-1) ^ j * x ^ (2 * j + 1) / (2 * j + 1)

private noncomputable def arctanPartial (x : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, arctanTerm x j

private theorem abs_arctanTerm_le {x : ℝ} (hx : |x| ≤ 1 / 4) (j : ℕ) :
    |arctanTerm x j| ≤ (1 / 4 : ℝ) ^ (j + 1) := by
  have hpos : 0 < (2 * j + 1 : ℝ) := by positivity
  unfold arctanTerm
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_of_pos hpos]
  calc
    _ ≤ |x| ^ (2 * j + 1) := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    _ ≤ (1 / 4 : ℝ) ^ (2 * j + 1) := pow_le_pow_left₀ (abs_nonneg _) hx _
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private theorem abs_arctanPartial_sub_le {x : ℝ} (hx : |x| ≤ 1 / 4) (n : ℕ) :
    |arctanPartial x n - Real.arctan x| ≤ (1 / 4 : ℝ) ^ n / 3 := by
  have hnorm : ‖x‖ < 1 := by rw [Real.norm_eq_abs]; linarith
  have hsum : HasSum (arctanTerm x) (Real.arctan x) := by
    convert Real.hasSum_arctan hnorm using 1
    funext j
    simp [arctanTerm]
  let tail := fun j => arctanTerm x (j + n)
  let geometric := fun j : ℕ => (1 / 4 : ℝ) ^ (j + (n + 1))
  have hgeom : Summable geometric :=
    (summable_nat_add_iff (n + 1)).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have habs : Summable (fun j => ‖tail j‖) := by
    apply hgeom.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    rw [Real.norm_eq_abs]
    simpa only [tail, geometric, add_assoc] using abs_arctanTerm_le hx (j + n)
  have htail : arctanPartial x n - Real.arctan x = -(∑' j, tail j) := by
    have he := hsum.summable.sum_add_tsum_nat_add n
    rw [hsum.tsum_eq] at he
    change arctanPartial x n + (∑' j, tail j) = Real.arctan x at he
    linarith
  rw [htail, abs_neg, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' j, ‖tail j‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' j, geometric j := habs.tsum_le_tsum (fun j => by
      rw [Real.norm_eq_abs]
      simpa only [tail, geometric, add_assoc] using abs_arctanTerm_le hx (j + n)) hgeom
    _ = _ := by
      simp only [geometric, pow_add, tsum_mul_right]
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

/-- Machin's arctangent series evaluated with rational arithmetic, then cast to the reals. -/
def rationalPiApproximation (terms : ℕ) : ℚ :=
  let series := fun (x : ℚ) =>
    ∑ j ∈ Finset.range terms, (-1) ^ j * x ^ (2 * j + 1) / (2 * j + 1)
  16 * series (1 / 5) - 4 * series (1 / 239)

private theorem rationalPiApproximation_real (terms : ℕ) :
    (rationalPiApproximation terms : ℝ) =
      16 * arctanPartial (1 / 5) terms - 4 * arctanPartial (1 / 239) terms := by
  push_cast [rationalPiApproximation, arctanPartial, arctanTerm]
  norm_num

/-- Terms of the rational sum give error bounded by a geometric tail. -/
theorem rationalPiApproximation_error (terms : ℕ) :
    |(rationalPiApproximation terms : ℝ) - Real.pi| ≤ (20 / 3) * (1 / 4 : ℝ) ^ terms := by
  have hπ := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  rw [← one_div, ← one_div] at hπ
  have hmain : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
    linarith only [hπ]
  rw [rationalPiApproximation_real, hmain]
  have he :
      16 * arctanPartial (1 / 5) terms - 4 * arctanPartial (1 / 239) terms -
        (16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239)) =
      16 * (arctanPartial (1 / 5) terms - Real.arctan (1 / 5)) +
      -4 * (arctanPartial (1 / 239) terms - Real.arctan (1 / 239)) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16),
    abs_of_nonpos (by norm_num : (-4 : ℝ) ≤ 0), neg_neg]
  linarith only [abs_arctanPartial_sub_le (x := 1 / 5) (by norm_num) terms,
    abs_arctanPartial_sub_le (x := 1 / 239) (by norm_num) terms]

/-- An extra two terms gives inverse-safe precision at every requested bit count. -/
theorem rationalPiApproximation_dyadicError (precision : ℕ) :
    |(rationalPiApproximation (precision + 2) : ℝ) - Real.pi| ≤ (1 / 2 : ℝ) ^ precision / 2 ∧
      2 < (rationalPiApproximation (precision + 2) : ℝ) := by
  have hp : (1 / 4 : ℝ) ^ precision ≤ (1 / 2 : ℝ) ^ precision :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) precision
  have hle := rationalPiApproximation_error (precision + 2)
  rw [pow_add] at hle
  have hbound : |(rationalPiApproximation (precision + 2) : ℝ) - Real.pi| ≤
      (1 / 2 : ℝ) ^ precision / 2 := by
    norm_num at hle
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) precision]
  refine ⟨hbound, ?_⟩
  have hpow : (1 / 2 : ℝ) ^ precision ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith [(abs_le.mp hbound).1, Real.pi_gt_three]

end PolynomialSystems
