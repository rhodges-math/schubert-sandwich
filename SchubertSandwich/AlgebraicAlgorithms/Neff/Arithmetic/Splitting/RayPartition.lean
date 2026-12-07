
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.GeometricGrid
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.Partition

/-! # The geometric partition of an oblique contour side -/

namespace PolynomialSystems

open Complex Set
open scoped Polynomial

/-- Partition parameters put the starting point before the geometric samples,
ending at the given terminal radius. -/
noncomputable def neffRayParameter (denominator precision count index : ℕ) : ℝ :=
  if index = 0 then 0 else
    neffGeometricRadius denominator precision (index - 1) /
      neffGeometricRadius denominator precision count

private theorem neffGeometricRadius_pos (denominator precision step : ℕ) :
    0 < neffGeometricRadius denominator precision step := by
  unfold neffGeometricRadius
  positivity

private theorem neffGeometricRadius_succ (denominator precision step : ℕ) :
    neffGeometricRadius denominator precision (step + 1) =
      (1 + 1 / (denominator : ℝ)) * neffGeometricRadius denominator precision step := by
  unfold neffGeometricRadius
  rw [pow_succ]
  ring

/-- Every sampled parameter is in the original side, in increasing order. -/
theorem neffRayParameter_spec {denominator : ℕ} (hden : 0 < denominator) (precision count : ℕ) :
    let t := neffRayParameter denominator precision count
    t 0 = 0 ∧ t (count + 1) = 1 ∧ (∀ i ≤ count + 1, t i ∈ Icc 0 1) ∧
      ∀ i < count + 1, t i < t (i + 1) := by
  let R := neffGeometricRadius denominator precision count
  have hR : 0 < R := neffGeometricRadius_pos _ _ _
  have hmono : StrictMono (neffGeometricRadius denominator precision) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [neffGeometricRadius_succ]
    have hd : 0 < (denominator : ℝ) := by exact_mod_cast hden
    have hstep : 1 < (1 + 1 / (denominator : ℝ)) := by linarith [one_div_pos.mpr hd]
    exact (lt_mul_iff_one_lt_left (neffGeometricRadius_pos _ _ _)).mpr hstep
  have h0 : neffRayParameter denominator precision count 0 = 0 := by simp [neffRayParameter]
  have hN : neffRayParameter denominator precision count (count + 1) = 1 := by
    simp [neffRayParameter, hR.ne', R]
  refine ⟨h0, hN, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => simp [h0]
    | succ i =>
      unfold neffRayParameter
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact ⟨div_nonneg (neffGeometricRadius_pos _ _ _).le hR.le,
        (div_le_one hR).mpr (hmono.monotone (by omega))⟩
  · intro i _
    cases i with
    | zero =>
      rw [h0, neffRayParameter, ite_eq_right (by decide : (0 + 1 : ℕ) ≠ 0)]
      exact div_pos (neffGeometricRadius_pos _ _ _) hR
    | succ i =>
      simp only [neffRayParameter, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact div_lt_div_of_pos_right (hmono (Nat.lt_succ_self i)) hR

private theorem contourPoint_neffRayParameter {denominator precision count index : ℕ}
    (hindex : index ≠ 0) (x : ℝ) (direction : ℂ) :
    let radius := neffGeometricRadius denominator precision count
    let a := (x : ℂ)
    let b := a + (radius : ℂ) * direction
    contourPoint a b (neffRayParameter denominator precision count index) =
      a + ((neffGeometricRadius denominator precision (index - 1) : ℝ) : ℂ) * direction := by
  let radius := neffGeometricRadius denominator precision count
  have hR : 0 < radius := neffGeometricRadius_pos _ _ _
  simp only [contourPoint, neffRayParameter, ite_eq_right hindex, add_sub_cancel_left,
    Complex.ofReal_div]
  rw [div_mul_eq_mul_div]
  have hRn : (radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  change (x : ℂ) + (↑(neffGeometricRadius denominator precision (index - 1)) * (↑radius *
    direction)) /
      ↑radius = _
  field_simp [hRn]

/-- The start panel and every geometric panel satisfy the quarter-distance
condition used by the Taylor error estimate. -/
theorem neffRayPanels_quarterDistance {denominator : ℕ} (hden : 0 < denominator)
    (precision count : ℕ) {x low high bound : ℝ} (hlow : 0 ≤ low) (hband : low ≤ high)
    (hbound : high ≤ bound) (hbound₁ : bound ≤ 1)
    (hstep : 4 * (1 / (denominator : ℝ)) * (1 + bound ^ 2) ≤ (high - low) / 2)
    {direction root : ℂ} (hdre : |direction.re| = 1)
    (hdim : |direction.im| = (low + high) / 2)
    (hroot : |root.im| < low * |root.re - x| ∨ high * |root.re - x| < |root.im|)
    (hcenter : 8 * (1 / 2 : ℝ) ^ precision ≤ ‖(x : ℂ) - root‖) :
    let radius := neffGeometricRadius denominator precision count
    let a := (x : ℂ)
    let b := a + (radius : ℂ) * direction
    let t := neffRayParameter denominator precision count
    ∀ i : ℕ, 4 * ‖contourPoint a b (t (i + 1)) - contourPoint a b (t i)‖ ≤
      ‖contourPoint a b (t i) - root‖ := by
  let radius := neffGeometricRadius denominator precision count
  let a := (x : ℂ)
  let b := a + (radius : ℂ) * direction
  let t := neffRayParameter denominator precision count
  change ∀ i : ℕ, 4 * ‖contourPoint a b (t (i + 1)) - contourPoint a b (t i)‖ ≤
    ‖contourPoint a b (t i) - root‖
  intro i
  have hpoint (j : ℕ) (hj : j ≠ 0) :
      contourPoint a b (t j) =
        a + (neffGeometricRadius denominator precision (j - 1) : ℂ) * direction :=
    contourPoint_neffRayParameter hj x direction
  cases i with
  | zero =>
    have hzero : contourPoint a b (t 0) = a := by simp [t, neffRayParameter]
    rw [hzero, hpoint 1 (by decide)]
    have hdir : ‖direction‖ ≤ 2 := by
      have h := Complex.norm_le_abs_re_add_abs_im direction
      rw [hdre, hdim] at h
      linarith
    simp only [Nat.sub_self, neffGeometricRadius, pow_zero, mul_one, add_sub_cancel_left,
      norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ)
        ^ precision)]
    have hlen : 4 * ((1 / 2 : ℝ) ^ precision * ‖direction‖) ≤ 8 * (1 / 2 : ℝ) ^ precision := by
      have hmul := mul_le_mul_of_nonneg_left hdir (pow_nonneg (by norm_num : 0 ≤ (1 / 2
        : ℝ)) precision)
      linarith
    exact hlen.trans hcenter
  | succ i =>
    rw [hpoint (i + 1 + 1) (by omega), hpoint (i + 1) (by omega)]
    simp only [Nat.add_sub_cancel, neffGeometricRadius_succ denominator precision i]
    have hd : 0 < (denominator : ℝ) := by exact_mod_cast hden
    exact splittingRay_step_le_quarter_distance hlow hband hbound
      (neffGeometricRadius_pos _ _ _).le (one_div_nonneg.mpr hd.le) hstep hdre hdim hroot


/-- The exact panel lengths are bounded below by the initial dyadic radius
divided by the step denominator. -/
theorem neffRayPanels_length_lower {denominator : ℕ} (hden : 0 < denominator)
    (precision count : ℕ) {x : ℝ} {direction : ℂ} (hdir : 1 ≤ ‖direction‖) :
    let R := neffGeometricRadius denominator precision count
    let a := (x : ℂ)
    let b := a + (R : ℂ) * direction
    let t := neffRayParameter denominator precision count
    ∀ i : ℕ, ((1 / 2 : ℝ) ^ precision) / denominator ≤
      ‖contourPoint a b (t (i + 1)) - contourPoint a b (t i)‖ := by
  let R := neffGeometricRadius denominator precision count
  let a := (x : ℂ)
  let b := a + (R : ℂ) * direction
  let t := neffRayParameter denominator precision count
  let δ := (1 / 2 : ℝ) ^ precision
  change ∀ i : ℕ, δ / denominator ≤ ‖contourPoint a b (t (i + 1)) - contourPoint a b (t i)‖
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd : 0 < (denominator : ℝ) := by exact_mod_cast hden
  have hd₁ : 1 ≤ (denominator : ℝ) := by exact_mod_cast hden
  have hpoint (j : ℕ) (hj : j ≠ 0) :
      contourPoint a b (t j) =
        a + (neffGeometricRadius denominator precision (j - 1) : ℂ) * direction :=
    contourPoint_neffRayParameter hj x direction
  intro i
  cases i with
  | zero =>
    have hzero : contourPoint a b (t 0) = a := by simp [t, neffRayParameter]
    have hone : contourPoint a b (t 1) = a + (δ : ℂ) * direction := by
      rw [hpoint 1 (by decide)]
      simp [neffGeometricRadius, δ]
    rw [hzero, hone, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    refine (div_le_self hδ.le hd₁).trans ?_
    exact le_mul_of_one_le_right hδ.le hdir
  | succ i =>
    let radius := neffGeometricRadius denominator precision i
    have hp₁ : contourPoint a b (t (i + 1)) = a + (radius : ℂ) * direction := by
      simp only [hpoint (i + 1) (by omega), Nat.add_sub_cancel, radius]
    have hp₂ : contourPoint a b (t (i + 1 + 1)) =
        a + (↑((1 + 1 / (denominator : ℝ)) * radius) : ℂ) * direction := by
      simp only [hpoint (i + 1 + 1) (by omega), Nat.add_sub_cancel,
        neffGeometricRadius_succ denominator precision i, radius]
    have he : contourPoint a b (t (i + 1 + 1)) - contourPoint a b (t (i + 1)) =
        (↑(radius / (denominator : ℝ)) : ℂ) * direction := by
      rw [hp₁, hp₂]
      push_cast
      ring
    change _ ≤ ‖contourPoint a b (t (i + 1 + 1)) - contourPoint a b (t (i + 1))‖
    have hbase : 1 ≤ (1 + 1 / (denominator : ℝ)) ^ i :=
      one_le_pow₀ (by linarith [one_div_pos.mpr hd])
    have hrad : δ ≤ radius := le_mul_of_one_le_right hδ.le hbase
    have hdiv : 0 ≤ radius / (denominator : ℝ) := div_nonneg (hδ.le.trans hrad) hd.le
    rw [he, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hdiv]
    exact (div_le_div_of_nonneg_right hrad hd.le).trans (le_mul_of_one_le_right hdiv hdir)

end PolynomialSystems
