import SchubertSandwich.Encodings.WordWidths
import SchubertSandwich.LinearProgramming.Words.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! # Exact coordinates after adding the affine displacement -/

namespace Sandwich

open Complexity LinearProgramming

/-- The numerator after adding a signed dyadic coordinate to the rational displacement. -/
def shiftedAffineCoordinateNum (E : ℕ) (C N D : ℤ) : ℤ :=
  C * D + 2 ^ E * N

/-- The common denominator of the dyadic coordinate and the rational displacement. -/
def shiftedAffineCoordinateDen (E : ℕ) (D : ℤ) : ℤ :=
  2 ^ E * D

/-- The affine coordinate retains a positive denominator. -/
theorem shiftedAffineCoordinateDen_pos (E : ℕ) {D : ℤ} (hD : 0 < D) :
    0 < shiftedAffineCoordinateDen E D :=
  mul_pos (pow_pos (by norm_num) _) hD

/-- The computed numerator and denominator give the exact lifted affine coordinate. -/
theorem shiftedAffineCoordinate_eq (E : ℕ) (C N : ℤ) {D : ℤ} (hD : 0 < D) :
    (shiftedAffineCoordinateNum E C N D : ℝ) / shiftedAffineCoordinateDen E D =
      (C : ℝ) / (2 : ℝ) ^ E + (N : ℝ) / D := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold shiftedAffineCoordinateNum shiftedAffineCoordinateDen
  push_cast
  field_simp

/-- A common width for the sum's exact numerator and denominator. -/
def shiftedAffineCoordinateWidth (centerWidth displacementWidth E : ℕ) : ℕ :=
  centerWidth + 2 * displacementWidth + E + 3

private theorem abs_le_fitting_power {V : ℕ} {a : ℤ} (h : Fits V a) : |a| ≤ (2 : ℤ) ^ V :=
  h.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))

/-- A signed dyadic center plus a signed rational displacement has polynomial-time words
with both outputs fitting at the derived width. -/
theorem shiftedAffineCoordinate_words {U V E : List Bool → ℕ} {C N D : List Bool → ℤ}
    (hc : WordFn U C) (hn : WordFn V N) (hd : WordFn V D) (he : UnaryFn E)
    (hcf : ∀ z, Fits (U z) (C z)) (hnf : ∀ z, Fits (V z) (N z))
    (hdf : ∀ z, Fits (V z) (D z)) :
    let W := fun z => shiftedAffineCoordinateWidth (U z) (V z) (E z)
    let num := fun z => shiftedAffineCoordinateNum (E z) (C z) (N z) (D z)
    let den := fun z => shiftedAffineCoordinateDen (E z) (D z)
    WordFn W num ∧ WordFn W den ∧
      (∀ z, Fits (W z) (num z)) ∧ (∀ z, Fits (W z) (den z)) := by
  intro W num den
  have hW : UnaryFn W :=
    ((hc.width.add ((UnaryFn.const 2).mul hn.width)).add he).add (UnaryFn.const 3)
  have hU (z : List Bool) : U z ≤ W z := by dsimp [W, shiftedAffineCoordinateWidth]; omega
  have hV (z : List Bool) : V z ≤ W z := by dsimp [W, shiftedAffineCoordinateWidth]; omega
  have c := hc.widen hW hU hcf
  have n := hn.widen hW hV hnf
  have d := hd.widen hW hV hdf
  have scale := (WordFn.const hW 2).pow he
  have scaleBound (z : List Bool) : |(2 : ℤ) ^ E z| ≤ 2 ^ E z :=
    (abs_of_nonneg (by positivity)).le
  refine ⟨(c.mul d).add (scale.mul n), scale.mul d, ?_, ?_⟩
  · intro z
    have left := abs_mul_le_two_pow (abs_le_fitting_power (hcf z)) (abs_le_fitting_power (hdf z))
    have right := abs_mul_le_two_pow (scaleBound z) (abs_le_fitting_power (hnf z))
    apply fits_of_abs_le_two_pow (abs_add_le_two_pow left right)
    dsimp [W, shiftedAffineCoordinateWidth]
    omega
  · intro z
    apply fits_of_abs_le_two_pow (abs_mul_le_two_pow (scaleBound z) (abs_le_fitting_power (hdf z)))
    dsimp [W, shiftedAffineCoordinateWidth]
    omega

end Sandwich
