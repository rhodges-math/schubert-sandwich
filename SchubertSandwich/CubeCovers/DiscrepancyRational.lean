import SchubertSandwich.CubeCovers.DiscrepancySlab
import SchubertSandwich.CubeCovers.RationalAffine
import SchubertSandwich.CubeCovers.Slab

/-! # Exact rational discrepancy descriptors

The bad case uses a normalized row. The two good cases use the computed rational
inverse and inverse norm. Every endpoint and radius uses rational arithmetic only.
-/

open Matrix
open scoped BigOperators

namespace CubeCovers.DiscrepancySlab

variable {d : ℕ}

/-- Interpret an exact rational descriptor in the real coordinate space. -/
def realCast (S : DiscrepancySlab ℚ d) : DiscrepancySlab ℝ d where
  row i := S.row i
  lower := S.lower
  upper := S.upper
  pivot := S.pivot
  radius := S.radius

/-- The exact strict-inner cutoff in inverse coordinates. -/
def goodCutoff (data : RationalAffineData d) (h ε : ℚ) : ℚ :=
  h / 2 - 2 * data.inverseNorm * ε

/-- The exact closed-outer bound in inverse coordinates. -/
def goodOuterBound (data : RationalAffineData d) (h ε : ℚ) : ℚ :=
  h / 2 + data.inverseNorm * ε

/-- The signed row of the one computed rational inverse. -/
def signedInverseRow (data : RationalAffineData d) (j : Fin d) (negative : Bool) : Fin d → ℚ :=
  if negative then -rationalMatrixInverse data.linear j else rationalMatrixInverse data.linear j

/-- The exact rational row tolerance of the bad-cube outer slab. -/
def badTolerance (A : Matrix (Fin d) (Fin d) ℚ) (normal : Fin d → ℚ) (h ε : ℚ) : ℚ :=
  h / 2 * (∑ i, |(normal ᵥ* A) i|) + ε * ∑ i, |normal i|

/-- The bad-cube descriptor, with pivot at a maximal normalized normal entry. -/
def bad (data : RationalAffineData d) (normal : Fin d → ℚ)
    (h K ε : ℚ) (pivot : Fin d) : DiscrepancySlab ℚ d where
  row := normal
  lower := -badTolerance data.linear normal h ε
  upper := badTolerance data.linear normal h ε
  pivot := pivot
  radius := (K + 1) * h

/-- The narrow signed inverse-row descriptor for the case `a² h ≤ 1`. -/
def goodSmall (data : RationalAffineData d) (h K ε : ℚ)
    (j : Fin d) (negative : Bool) (pivot : Fin d) : DiscrepancySlab ℚ d where
  row := signedInverseRow data j negative
  lower := goodCutoff data h ε
  upper := goodOuterBound data h ε
  pivot := pivot
  radius := (K + 1) * h

/-- The full maximal inverse-row descriptor for the case `a² h > 1`. -/
def goodLarge (data : RationalAffineData d) (h K ε : ℚ)
    (j pivot : Fin d) : DiscrepancySlab ℚ d where
  row := rationalMatrixInverse data.linear j
  lower := -goodOuterBound data h ε
  upper := goodOuterBound data h ε
  pivot := pivot
  radius := (K + 1) * h

/-- The width of the signed inverse-row band is exactly three inverse-norm error allowances. -/
theorem goodSmall_row_width (data : RationalAffineData d) (h K ε : ℚ)
    (j : Fin d) (negative : Bool) (pivot : Fin d) :
    (goodSmall data h K ε j negative pivot).upper -
      (goodSmall data h K ε j negative pivot).lower = 3 * data.inverseNorm * ε := by
  simp only [goodSmall, goodCutoff, goodOuterBound]
  ring

/-- The full inverse-row band has twice the closed inverse-coordinate radius as width. -/
theorem goodLarge_row_width (data : RationalAffineData d) (h K ε : ℚ) (j pivot : Fin d) :
    (goodLarge data h K ε j pivot).upper - (goodLarge data h K ε j pivot).lower =
      2 * goodOuterBound data h ε := by
  simp only [goodLarge]
  ring

/-- Casting the fixed nonpivot contribution commutes with its exact rational computation. -/
theorem offPivot_realCast (S : DiscrepancySlab ℚ d) (f x : Fin d → ℚ) :
    S.realCast.offPivot (fun i => (f i : ℝ)) (fun i => (x i : ℝ)) =
      (S.offPivot f x : ℝ) := by
  simp only [offPivot, realCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub]

/-- Rational lower endpoints are the exact real endpoints at rational fixed coordinates. -/
theorem pivotLower_realCast (S : DiscrepancySlab ℚ d) (f x : Fin d → ℚ) :
    S.realCast.pivotLower (fun i => (f i : ℝ)) (fun i => (x i : ℝ)) =
      (S.pivotLower f x : ℝ) := by
  unfold pivotLower
  rw [offPivot_realCast]
  simp only [realCast, Rat.cast_min, Rat.cast_add, Rat.cast_div, Rat.cast_sub]

/-- Rational upper endpoints are the exact real endpoints at rational fixed coordinates. -/
theorem pivotUpper_realCast (S : DiscrepancySlab ℚ d) (f x : Fin d → ℚ) :
    S.realCast.pivotUpper (fun i => (f i : ℝ)) (fun i => (x i : ℝ)) =
      (S.pivotUpper f x : ℝ) := by
  unfold pivotUpper
  rw [offPivot_realCast]
  simp only [realCast, Rat.cast_max, Rat.cast_add, Rat.cast_div, Rat.cast_sub]

end CubeCovers.DiscrepancySlab
