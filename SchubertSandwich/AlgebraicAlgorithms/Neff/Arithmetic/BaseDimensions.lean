
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.BalancedDiamond
import Mathlib.Data.Int.Interval

/-! # Base width and the dyadic shift height -/

namespace PolynomialSystems

open Finset

/-- The balanced diamond bounds imaginary magnitude by its height and horizontal displacement by
height divided by slope. -/
theorem diamond_coordinate_bounds {center height slope : ℝ} (hs : 0 < slope)
    {z : ℂ} (hz : inBalancedDiamond center height slope z) :
    |z.im| ≤ height ∧ |z.re - center| ≤ height / slope := by
  unfold inBalancedDiamond at hz
  have h1 : 0 ≤ slope * |z.re - center| := mul_nonneg hs.le (abs_nonneg _)
  have h2 : 0 ≤ |z.im| := abs_nonneg _
  refine ⟨by linarith, (le_div_iff₀ hs).mpr ?_⟩
  linarith

/-- A diamond containing two separated roots gives a quantitative lower bound
on the width of its base. -/
theorem diamond_base_width_of_two_roots {center height slope : ℝ}
    (hheight : 0 ≤ height) (hs : 0 < slope) (hsone : slope ≤ 1)
    {r s : ℂ} (hr : inBalancedDiamond center height slope r)
    (hs' : inBalancedDiamond center height slope s) :
    ‖r - s‖ ≤ 2 * ((center + height / slope) - (center - height / slope)) := by
  obtain ⟨hri, hrr⟩ := diamond_coordinate_bounds hs hr
  obtain ⟨hsi, hsr⟩ := diamond_coordinate_bounds hs hs'
  have hre : |(r - s).re| ≤ 2 * (height / slope) := by
    have ht := abs_add_le (r.re - center) (center - s.re)
    rw [sub_add_sub_cancel, abs_sub_comm center s.re] at ht
    simpa only [Complex.sub_re] using (by linarith : |r.re - s.re| ≤ 2 * (height / slope))
  have him : |(r - s).im| ≤ 2 * height := by
    have ht := abs_add_le r.im (-s.im)
    rw [← sub_eq_add_neg, abs_neg] at ht
    simpa only [Complex.sub_im] using (by linarith : |r.im - s.im| ≤ 2 * height)
  have hdiv : height ≤ height / slope :=
    (le_div_iff₀ hs).mpr (mul_le_of_le_one_right hheight hsone)
  have hn := Complex.norm_le_abs_re_add_abs_im (r - s)
  linarith

/-- A bounded list of powers of two contains a height with the required half-open factor-two
relation. -/
theorem exists_dyadic_height {first last : ℤ} {height : ℝ} (hseq : first ≤ last)
    (hfirst : (2 : ℝ) ^ first ≤ height) (hlast : height ≤ (2 : ℝ) ^ last) :
    ∃ j ∈ Finset.Icc first last, (2 : ℝ) ^ (j - 1) < height ∧ height ≤ (2 : ℝ) ^ j := by
  let heights := (Finset.Icc first last).filter fun j : ℤ => height ≤ (2 : ℝ) ^ j
  have hlm : last ∈ heights := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hseq, le_rfl⟩, hlast⟩
  have hn : heights.Nonempty := ⟨last, hlm⟩
  let j := heights.min' hn
  obtain ⟨hj, hheight⟩ := Finset.mem_filter.mp (show j ∈ heights from Finset.min'_mem _ _)
  refine ⟨j, hj, ?_, hheight⟩
  obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
  by_cases h : first = j
  · have hpow : (2 : ℝ) ^ (j - 1) < (2 : ℝ) ^ j :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    exact hpow.trans_le (h ▸ hfirst)
  · by_contra! hbad
    have hmem : j - 1 ∈ heights := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hbad⟩
    have hle := Finset.min'_le heights (j - 1) hmem
    change j ≤ j - 1 at hle
    omega

end PolynomialSystems
