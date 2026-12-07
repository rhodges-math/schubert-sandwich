
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.BalancedDiamond
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.SplittingCandidates
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.ComplexClearance

/-! # The mean supplies the splitting candidate for small degrees -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators Classical

/-- The mean of the real coordinates can be read from the penultimate coefficient. -/
noncomputable def meanRealRootCoordinate {ι : Type*} [Fintype ι] (roots : ι → ℂ) : ℝ :=
  (∑ i, (roots i).re) / Fintype.card ι

/-- A small perturbation of the mean leaves at least one root outside each
closed cone. A cone containing every root would force the diameter below the separation. -/
theorem near_mean_closedCone_card_lt {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (hcard : 2 ≤ Fintype.card ι) {clearance x : ℝ} (hc : 0 < clearance)
    (hsep : ∀ i j, i ≠ j → 8 * Fintype.card ι * clearance < ‖roots i - roots j‖)
    (hmean : |x - meanRealRootCoordinate roots| ≤ 4 * clearance) (side : Bool) :
    (univ.filter fun i => splittingCone side x ((Fintype.card ι : ℝ)⁻¹) (roots i)).card <
      Fintype.card ι := by
  let n := Fintype.card ι
  let μ := meanRealRootCoordinate roots
  let d := fun i => if side then (roots i).re - x else x - (roots i).re
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn₂ : 2 ≤ (n : ℝ) := by exact_mod_cast hcard
  let cones := univ.filter fun i => splittingCone side x ((n : ℝ)⁻¹) (roots i)
  by_contra! hfull
  have hall : cones = univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [cones] using hfull)
  have hc_i (i : ι) : |(roots i).im| ≤ (n : ℝ)⁻¹ * d i := by
    have hi : i ∈ cones := by rw [hall]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hi).2
  have hd₀ (i : ι) : 0 ≤ d i := by
    by_contra! hneg
    linarith [hc_i i, abs_nonneg (roots i).im, mul_neg_of_pos_of_neg (inv_pos.mpr hn) hneg]
  have hμ : (∑ i, (roots i).re) = (n : ℝ) * μ := by
    dsimp [μ, meanRealRootCoordinate]
    field_simp [hn.ne']
    rfl
  have hdSum : (∑ i, d i) ≤ (n : ℝ) * (4 * clearance) := by
    have hbound := abs_le.mp hmean
    cases side
    · simp only [d, Bool.false_eq_true, ite_false, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hμ]
      have h := mul_le_mul_of_nonneg_left hbound.2 hn.le
      dsimp only [n] at h
      linarith
    · simp only [d, ite_true, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hμ]
      have h := mul_le_mul_of_nonneg_left hbound.1 hn.le
      dsimp only [n] at h
      linarith
  have hd (i : ι) : d i ≤ (n : ℝ) * (4 * clearance) :=
    (Finset.single_le_sum (f := d) (fun j _ => hd₀ j) (Finset.mem_univ i)).trans hdSum
  have hi (i : ι) : |(roots i).im| ≤ 4 * clearance := calc
    _ ≤ (n : ℝ)⁻¹ * d i := hc_i i
    _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (4 * clearance)) :=
      mul_le_mul_of_nonneg_left (hd i) (inv_pos.mpr hn).le
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
  obtain ⟨i, _, j, _, hij⟩ := Finset.one_lt_card.mp
    (show 1 < (univ : Finset ι).card by rw [Finset.card_univ]; omega)
  have hre : |(roots i - roots j).re| ≤ (n : ℝ) * (4 * clearance) := by
    have h := abs_le.mpr (show -((n : ℝ) * (4 * clearance)) ≤ d i - d j ∧
      d i - d j ≤ (n : ℝ) * (4 * clearance) from
      ⟨by linarith [hd₀ i, hd j], by linarith [hd₀ j, hd i]⟩)
    cases side
    · simpa only [d, Bool.false_eq_true, ite_false, sub_sub_sub_cancel_left, Complex.sub_re,
        abs_sub_comm (roots j).re (roots i).re] using h
    · have he : d i - d j = (roots i - roots j).re := by simp [d, Complex.sub_re]
      rwa [he] at h
  have him : |(roots i - roots j).im| ≤ 8 * clearance := by
    have h := abs_sub_le ((roots i).im) 0 ((roots j).im)
    simp only [sub_zero, zero_sub, abs_neg] at h
    simp only [Complex.sub_im]
    linarith [hi i, hi j]
  have hnorm := Complex.norm_le_abs_re_add_abs_im (roots i - roots j)
  nlinarith [hsep i j hij, mul_nonneg (sub_nonneg.mpr hn₂) hc.le]

/-- The exact mean is the real part of the negative penultimate coefficient
divided by the degree, for the monic factored polynomial used in the split. -/
theorem meanRealRootCoordinate_eq_penultimate {ι : Type*} [Fintype ι] (roots : ι → ℂ) :
    meanRealRootCoordinate roots =
      -((∏ i, (X - C (roots i))).nextCoeff).re / Fintype.card ι := by
  rw [prod_X_sub_C_nextCoeff roots, Complex.neg_re, neg_neg, Complex.re_sum]
  rfl

/-- The floor-rounded mean followed by the sign move stays close to the mean,
inside the cap, on the finer grid, and clear of every complex root. -/
theorem exists_roundedMeanCandidate {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (hcard : 2 ≤ Fintype.card ι) {p : ℝ[X]} (hp : IsCoprime p p.derivative)
    {radius cap clearance : ℝ} (hc : 0 < clearance) (hbound : ∀ i, ‖roots i‖ ≤ radius)
    (hslack : 16 * clearance ≤ cap - radius)
    (hsep : ∀ i j, i ≠ j → 8 * Fintype.card ι * clearance < ‖roots i - roots j‖)
    (hsepAll : ∀ z w : ℂ, (p.map Complex.ofRealHom).eval z = 0 →
      (p.map Complex.ofRealHom).eval w = 0 → z ≠ w → 3 * clearance < ‖z - w‖) :
    ∃ x ∈ roundedSplittingCandidates p (meanRealRootCoordinate roots) 0 cap clearance,
      |x| < cap ∧
      (∀ side, (univ.filter fun i => splittingCone side x ((Fintype.card ι : ℝ)⁻¹)
        (roots i)).card < Fintype.card ι) ∧
      (∃ k : ℤ, x = (k : ℝ) * clearance) ∧
      ∀ z, (p.map Complex.ofRealHom).eval z = 0 → clearance < ‖(x : ℂ) - z‖ := by
  let n := Fintype.card ι
  let μ := meanRealRootCoordinate roots
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hμ : |μ| ≤ radius := by
    dsimp [μ, meanRealRootCoordinate]
    rw [abs_div, abs_of_pos hn]
    apply (div_le_iff₀ hn).mpr
    calc
      _ ≤ ∑ i, |(roots i).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, radius := Finset.sum_le_sum fun i _ =>
        (Complex.abs_re_le_norm _).trans (hbound i)
      _ = _ := by simp [n, mul_comm]
  have hc' : 0 < 2 * clearance := by linarith
  have hclip : min cap (max (-cap) μ) = μ := by
    have hb := abs_le.mp hμ
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  let k : ℤ := ⌊μ / (2 * clearance)⌋
  let rounded := (k : ℝ) * (2 * clearance)
  have hr₁ : rounded ≤ μ := (le_div_iff₀ hc').mp (Int.floor_le _)
  have hr₂ : μ < ((k : ℝ) + 1) * (2 * clearance) := (div_lt_iff₀ hc').mp (Int.lt_floor_add_one _)
  have hround : |rounded - μ| ≤ 2 * clearance := by
    dsimp only [rounded] at hr₁ ⊢
    apply abs_le.mpr
    constructor <;> linarith
  have hmem : rounded ∈ neighboringGridPoints (2 * clearance) μ := by
    simp [rounded, k, neighboringGridPoints]
  let x := moveSplittingPoint p rounded clearance
  have hx : x ∈ roundedSplittingCandidates p μ 0 cap clearance :=
    List.mem_map.mpr ⟨rounded,
      List.mem_flatMap.mpr ⟨μ, by simp, by rwa [hclip]⟩, rfl⟩
  have hmove := moveSplittingPoint_displacement_le p rounded clearance hc.le
  have hnear : |x - μ| ≤ 4 * clearance := by
    have h := abs_sub_le x rounded μ
    change |x - rounded| ≤ _ at hmove
    linarith
  have hcap : |x| < cap := by
    have h := abs_sub_le x μ 0
    simp only [sub_zero] at h
    linarith
  exact ⟨x, hx, hcap, near_mean_closedCone_card_lt roots hcard hc hsep hnear,
    roundedSplittingCandidates_lattice _ _ _ _ _ hx,
    fun z hz => moveSplittingPoint_clears_complexRoots hp hc hsepAll hz⟩

end PolynomialSystems
