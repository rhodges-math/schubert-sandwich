import SchubertSandwich.Paper.DyadicGridGeometry
import SchubertSandwich.Paper.ParameterBounds
import Mathlib.Analysis.Real.Sqrt

/-! # Numerical margins at every dyadic source cutoff -/

namespace Sandwich

/-- The side cutoff supplies all of the affine, derivative, and distance margins. -/
theorem meshMargins_at {n : ℕ} (hn : 0 < n) (h : ℝ) (hh : 0 < h)
    (hSmall : h ≤ 1 / (1000 * coordinateDimension n * ((coverBound n : ℝ) + 1))) :
    let d : ℝ := coordinateDimension n
    let K : ℝ := coverBound n
    let δ := h ^ 3
    let ε := K * h ^ 2 / 4
    h ≤ 1 / (1000 * d * (K + 1)) ∧ h ≤ 1 / 32 ∧
    δ = h ^ 3 ∧ δ ≤ K * h ^ 2 / 32 ∧
    δ + δ * h / 2 + K * h ^ 2 / 8 < ε ∧
    K * h / 2 + δ < 1 / 2 ∧
    Real.sqrt d * (δ + (K + 1) * h) ≤ 2 * d * (K + 1) * h ∧
    2 * d * (K + 1) * h < 1 / 100 := by
  let d : ℝ := coordinateDimension n
  let K : ℝ := coverBound n
  let δ := h ^ 3
  have hd : 1 ≤ d := by
    change (1 : ℝ) ≤ (coordinateDimension n : ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (coordinateDimension_pos hn)
  have hK : 1 ≤ K := by
    change (1 : ℝ) ≤ (coverBound n : ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (coverBound_pos hn)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hScale : h * (1000 * d * (K + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hSmall
  have hM : 1 ≤ K + 1 := by linarith
  have hKsmall : (K + 1) * h ≤ 1 / 1000 := by
    have hdim := mul_le_mul_of_nonneg_right hd (show 0 ≤ (K + 1) * h by positivity)
    nlinarith only [hScale, hdim]
  have h32 : h ≤ 1 / 32 := by
    nlinarith only [hKsmall, mul_le_mul_of_nonneg_right hM hh.le]
  have hcube : δ = h ^ 3 := rfl
  have hδQuad : δ ≤ K * h ^ 2 / 32 := by
    rw [hcube]
    have h := mul_le_mul_of_nonneg_right (show h ≤ K / 32 by linarith) (sq_nonneg h)
    nlinarith only [h]
  have hδLinear : δ ≤ h := by
    rw [hcube]
    have h1 : h ≤ 1 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right h1 hh.le,
      mul_le_mul_of_nonneg_right h1 (sq_nonneg h)]
  have hsum := mul_le_mul_of_nonneg_left (show h ≤ 1 by linarith) hδ
  have hsqrt : Real.sqrt d ≤ d :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hbranch : δ + (K + 1) * h ≤ 2 * ((K + 1) * h) := by
    nlinarith only [hδLinear, mul_le_mul_of_nonneg_right hM hh.le]
  dsimp only
  refine ⟨hSmall, h32, hcube, hδQuad, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hδQuad, hsum, show 0 < K * h ^ 2 by positivity]
  · nlinarith only [hKsmall, hδLinear, mul_le_mul_of_nonneg_right hM hh.le, hh.le]
  · calc
      _ ≤ d * (δ + (K + 1) * h) := mul_le_mul_of_nonneg_right hsqrt (by positivity)
      _ ≤ d * (2 * ((K + 1) * h)) := mul_le_mul_of_nonneg_left hbranch (by positivity)
      _ = _ := by ring
  · nlinarith only [hScale]


/-- The dyadic evaluation tolerance is the cube of the rational side. -/
theorem dyadicCubeEvalError_eq_cube (p : ℕ) : dyadicCubeEvalError p = dyadicCubeSide p ^ 3 := by
  simp only [dyadicCubeEvalError, dyadicCubeSide, inv_pow, ← pow_mul, Nat.mul_comm]

/-- Each rank and exponent satisfying the prescribed cutoff has the required margins. -/
theorem dyadicMeshMargins {n p : ℕ} (hn : 0 < n)
    (hsmall : (dyadicCubeSide p : ℝ) ≤ 1 / (1000 * coordinateDimension n *
      ((coverBound n : ℝ) + 1))) :
    let d : ℝ := coordinateDimension n
    let K : ℝ := coverBound n
    let h : ℝ := dyadicCubeSide p
    let δ : ℝ := dyadicCubeEvalError p
    let ε := K * h ^ 2 / 4
    h ≤ 1 / (1000 * d * (K + 1)) ∧ h ≤ 1 / 32 ∧
    δ = h ^ 3 ∧ δ ≤ K * h ^ 2 / 32 ∧
    δ + δ * h / 2 + K * h ^ 2 / 8 < ε ∧
    K * h / 2 + δ < 1 / 2 ∧
    Real.sqrt d * (δ + (K + 1) * h) ≤ 2 * d * (K + 1) * h ∧
    2 * d * (K + 1) * h < 1 / 100 := by
  have hpos : (0 : ℝ) < dyadicCubeSide p := by exact_mod_cast dyadicCubeSide_pos p
  simpa only [dyadicCubeEvalError_eq_cube, Rat.cast_pow] using
    meshMargins_at hn (dyadicCubeSide p : ℝ) hpos hsmall

end Sandwich
