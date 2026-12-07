import SchubertSandwich.Paper.RationalTargetScalars
import SchubertSandwich.Paper.RationalTargetWire
import SchubertSandwich.Paper.CubeCenterTable
import SchubertSandwich.LinearProgramming.Matrix.RowReductionFP
import SchubertSandwich.LinearProgramming.Matrix.SlabBoxFP

/-! # Integer data for the rational-target tests -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming CubeCovers

/-- The source exponent and the encodings of the instance, cube and target. -/
structure RationalTargetRecord where
  /-- The encoded permutation triple. -/
  instanceCode : List Bool
  /-- The exponent of the reciprocal dyadic side length. -/
  exponent : ℕ
  /-- The interval indices of the cube, one fixed-width field per coordinate. -/
  cubeCode : List Bool
  /-- The signed numerators and positive denominators of the target coordinates. -/
  targetCode : List Bool
  /-- A signed word width sufficient for all unscaled center numerators. -/
  centerWidth : ℕ
  /-- The integer value column (zero) and the succeeding Jacobian columns. -/
  centerCoordinate : ℕ → ℕ → ℤ
  /-- The integer numerator of the distance estimate at the center. -/
  centerMarker : ℤ
  /-- Every queried value and Jacobian numerator fits the chosen width. -/
  coordinate_fits : ∀ c i, Fits centerWidth (centerCoordinate c i)
  /-- The distance numerator fits the same width. -/
  marker_fits : Fits centerWidth centerMarker

namespace RationalTargetRecord

/-- Evaluate the center of an ordinary grid witness. -/
def onGrid (z : List Bool) (p : ℕ) (grid target : List Bool) : RationalTargetRecord :=
  let index := fixedFields p (coordinateDimension (inputDimension z)) grid
  { instanceCode := z
    exponent := p
    cubeCode := grid
    targetCode := target
    centerWidth := cubeCenterWorkingWidth z p
    centerCoordinate := cubeCenterCoordinateNumerator z p index
    centerMarker := cubeCenterMarkerNumerator z p index
    coordinate_fits := cubeCenterCoordinateNumerator_fits z p index
    marker_fits := cubeCenterMarkerNumerator_fits z p index }

/-- Evaluate an encoded signed dyadic center, including translated angular lifts. -/
def atDyadicCenter (z : List Bool) (p : ℕ) (grid target : List Bool) (exponent : ℕ)
    (point : List Bool) : RationalTargetRecord where
  instanceCode := z
  exponent := p
  cubeCode := grid
  targetCode := target
  centerWidth := dyadicCenterWorkingWidth z p exponent point
  centerCoordinate := dyadicCenterCoordinateNumerator z p exponent point
  centerMarker := dyadicCenterMarkerNumerator z p exponent point
  coordinate_fits := dyadicCenterCoordinateNumerator_fits z p exponent point
  marker_fits := dyadicCenterMarkerNumerator_fits z p exponent point

variable (x : RationalTargetRecord)

/-- The rank read from the Schubert input. -/
abbrev rank : ℕ := inputDimension x.instanceCode

/-- The number of source and target coordinates. -/
abbrev dim : ℕ := coordinateDimension x.rank

/-- One field per coordinate represents the dyadic cube. -/
abbrev index : CubeIndex x.rank x.exponent :=
  fixedFields x.exponent x.dim x.cubeCode

/-- The common denominator of the center approximation. -/
abbrev scale : ℤ := centerScale x.rank x.exponent

/-- Integer Jacobian of the center approximation. -/
abbrev jacobian (i j : ℕ) : ℤ :=
  x.centerCoordinate (j + 1) i

/-- Integer center value of the affine approximation. -/
abbrev value (i : ℕ) : ℤ :=
  x.centerCoordinate 0 i

/-- The real-geometric affine tests use exactly these common-denominator coefficients. -/
def data : RationalAffineData x.dim :=
  RationalAffineData.ofIntegerData x.scale (fun i j => x.jacobian i j)
    (fun i => x.value i) x.centerMarker

/-- The conditioning budget at the center denominator. -/
abbrev budget : ℤ := centerGoodNum x.rank x.exponent

/-- The common positive denominator of the input target. -/
abbrev targetDen : ℤ := rationalTargetCommonDen x.targetCode x.dim

/-- The common-denominator target numerator. -/
abbrev targetNum (i : ℕ) : ℤ := rationalTargetCommonNum x.targetCode x.dim i

/-- The positive common denominator of the affine and target data. -/
abbrev combinedScale : ℤ := x.targetDen * x.scale

/-- The rescaled half-mesh numerator. -/
abbrev radius : ℤ := x.targetDen * centerRadiusNum x.rank x.exponent

/-- The rescaled affine-error numerator. -/
abbrev error : ℤ := x.targetDen * centerErrorNum x.rank x.exponent

/-- The rescaled Jacobian. -/
abbrev matrix (i j : ℕ) : ℤ := x.targetDen * x.jacobian i j

/-- The cleared target displacement from the affine value. -/
abbrev residual (i : ℕ) : ℤ :=
  rationalTargetResidual x.scale x.targetDen x.targetNum x.value i

/-- The normal of the same rational Jacobian uses the unscaled center data. -/
abbrev normal (i : ℕ) : ℤ := slabNormalNumerator x.jacobian x.dim x.scale i

/-- The bound used on every coordinate in the failed-test box. -/
abbrev boxScale : ℤ := (coverBound x.rank : ℤ) + 1

/-- The exact passing test on the encoded center data. -/
def Pass : Prop := inverseGoodTest x.jacobian x.dim x.scale x.budget x.scale

/-- The exact cutoff on the center's marker approximation. -/
def Retained : Prop :=
  x.centerMarker ≤ x.scale

/-- The strictly interior comparison on passing cubes. -/
def Core : Prop := inverseInnerTest x.matrix x.dim x.combinedScale x.radius x.error x.residual

/-- The closed inverse-coordinate comparison on passing cubes. -/
def InverseOuter : Prop :=
  inverseOuterTest x.matrix x.dim x.combinedScale x.radius x.error x.residual

/-- The closed box and slab comparisons on failing cubes. -/
def SlabOuter : Prop :=
  slabBoxTest x.dim x.combinedScale x.boxScale x.radius x.error x.matrix x.normal x.residual

end RationalTargetRecord

end Sandwich
