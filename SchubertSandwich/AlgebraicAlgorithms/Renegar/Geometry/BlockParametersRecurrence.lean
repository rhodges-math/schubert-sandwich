import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.BlockParametersDecode
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.OrdinalDirectory
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ExpandedDirectoryFields

/-! # The static numeric state of fixed-block Renegar elimination -/

namespace PolynomialSystems

open Complexity RelativizedClasses

/-- The geometric scale used by the quantitative block projection bounds. -/
def renegarBlockScale (shape : RealQEShape) : ℕ := shape.geometrySize + 2

/-- The scale for the block recurrence is at least three. -/
theorem renegarBlockScale_three_le (shape : RealQEShape) : 3 ≤ renegarBlockScale shape := by
  unfold renegarBlockScale RealQEShape.geometrySize
  omega

/-- The common projection-growth exponent depends on the fixed block cap. -/
def renegarProjectionPower (limit : ℕ) : ℕ := 1 + 8 * (limit + 1)

/-- All projection weight updates fit this geometric exponent. -/
def renegarProjectionExponent (limit : ℕ) (shape : RealQEShape) : ℕ :=
  renegarBlockScale shape ^ renegarProjectionPower limit

/-- Counts and bounds fixed by the shape of the remaining quantified prefix. -/
structure RenegarBlockParameters where
  /-- Exact number of tests in the state. -/
  tests : ℕ
  /-- Common total degree cap. -/
  degree : ℕ
  /-- The coefficient weight is bounded by two to this exponent. -/
  weight : ℕ

namespace RenegarBlockParameters

/-- The sample-system degree is a strict even enlargement of the input degree. -/
def evenDegree (source : RenegarBlockParameters) : ℕ := 2 * (source.degree + 1)

/-- The positive even degree used to perturb a block is greater than one. -/
theorem evenDegree_gt_one (source : RenegarBlockParameters) : 1 < source.evenDegree := by
  unfold evenDegree
  omega

/-- The perturbing degree is even. -/
theorem evenDegree_even (source : RenegarBlockParameters) : Even source.evenDegree :=
  ⟨source.degree + 1, Nat.two_mul _⟩

/-- The perturbing degree strictly exceeds the stored degree bound. -/
theorem degree_le_evenDegree_sub_one (source : RenegarBlockParameters) :
    source.degree ≤ source.evenDegree - 1 := by
  unfold evenDegree
  omega

/-- The three updates are those of block projection with a common weight allowance. -/
def advance (source : RenegarBlockParameters) (fiberWidth exponent : ℕ) : RenegarBlockParameters :=
  ⟨(samplingProjectionOrdinal source.tests fiberWidth source.evenDegree).size,
    samplingProjectionBaseDegree fiberWidth source.evenDegree source.degree,
    (source.weight + 1) * 2 ^ exponent⟩

/-- Compact binary descriptions of the three independent fields. -/
def HasDirectory (source : List Bool → RenegarBlockParameters) : Prop :=
  DirectoryNat (fun packet => (source packet).tests) ∧
  DirectoryNat (fun packet => (source packet).degree) ∧
  DirectoryNat (fun packet => (source packet).weight)

/-- The descriptor directory computes the perturbing even degree. -/
theorem HasDirectory.evenDegree {source : List Bool → RenegarBlockParameters}
    (directory : HasDirectory source) : DirectoryNat (fun packet => (source packet).evenDegree) :=
  (DirectoryNat.constant 2).mul (directory.2.1.add (DirectoryNat.constant 1))

end RenegarBlockParameters

/-- Initial bounds store the three original input shape parameters. -/
def renegarInitialBlockParameters (shape : RealQEShape) : RenegarBlockParameters :=
  let s := renegarBlockScale shape
  ⟨shape.atomCount, shape.degreeBound, shape.coefficientWidth + s * s⟩

/-- The exact static descriptors advance from the right and hold after the final block. -/
def renegarBlockParameters (limit : ℕ) (shape : RealQEShape) : ℕ → RenegarBlockParameters
  | 0 => renegarInitialBlockParameters shape
  | stage + 1 =>
    let source := renegarBlockParameters limit shape stage
    if stage < shape.blocks.length then
      source.advance (renegarBlockWidthFromRight shape stage) (renegarProjectionExponent
        limit shape)
    else source

/-- The scale and its fixed projection power are available as unary quantities. -/
theorem qeExpandedBlockScale_unary (limit : ℕ) :
    UnaryFn (fun packet => renegarBlockScale (qeExpandedShape limit packet)) :=
  (qeExpandedGeometry_unary limit).add (UnaryFn.const 2)

end PolynomialSystems
