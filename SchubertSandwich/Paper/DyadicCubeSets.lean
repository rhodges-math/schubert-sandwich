import SchubertSandwich.Paper.SamplingGrids
import SchubertSandwich.CubeCovers.RationalAffine
import SchubertSandwich.CubeCovers.InverseBox
import SchubertSandwich.CubeCovers.Slab
import SchubertSandwich.LinearProgramming.Matrix.RowReductionNormal

/-! # Affine tests at an arbitrary dyadic mesh -/

namespace Sandwich

open Set CubeCovers Matrix

/-- The rational side of a source cube. -/
abbrev dyadicCubeSide (p : ℕ) : ℚ := ((2 : ℚ) ^ p)⁻¹

/-- The rational tolerance for center evaluations. -/
abbrev dyadicCubeEvalError (p : ℕ) : ℚ := ((2 : ℚ) ^ (3 * p))⁻¹

/-- The real affine enclosure radius. -/
noncomputable abbrev dyadicCubeError (n p : ℕ) : ℝ :=
  (coverBound n : ℝ) * (dyadicCubeSide p : ℝ) ^ 2 / 4

/-- The rational matrix is invertible and sufficiently well conditioned. -/
abbrev dyadicCubeGood {n : ℕ} (p : ℕ) (data : RationalAffineData (coordinateDimension n)) : Prop :=
  data.Good (dyadicCubeEvalError p) (coverBound n) (dyadicCubeSide p)

/-- The closed outer test uses inverse coordinates or the computed normal. -/
noncomputable abbrev dyadicCubeOuter {n : ℕ} (p : ℕ)
    (data : RationalAffineData (coordinateDimension n)) :
    Set (Fin (coordinateDimension n) → ℝ) := by
  classical
  let r := (dyadicCubeSide p : ℝ) / 2
  let ε := dyadicCubeError n p
  exact if hgood : dyadicCubeGood p data then
    inverseBox data.realValue (data.realEquiv hgood.1) r ε
  else
    let normal := fun i => (LinearProgramming.slabNormal data.linear i : ℝ)
    slabBox data.realValue normal (((coverBound n : ℝ) + 1) * r + ε)
      (r * rowOneNorm (normal ᵥ* data.linear.map (algebraMap ℚ ℝ)) + ε * rowOneNorm normal)

/-- The strict inverse-coordinate test, empty if the derivative is singular. -/
noncomputable abbrev dyadicCubeInner {n : ℕ} (p : ℕ)
    (data : RationalAffineData (coordinateDimension n)) : Set (Fin (coordinateDimension n) → ℝ) :=
  if hdet : data.linear.det ≠ 0 then
    innerSet data.realValue (data.realEquiv hdet) ((dyadicCubeSide p : ℝ) / 2) (dyadicCubeError n p)
  else ∅

end Sandwich
