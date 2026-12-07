import SchubertSandwich.Paper.ConditionalShiftWitnessWords
import SchubertSandwich.Paper.ConditionalShiftAffineWords
import SchubertSandwich.Paper.ConditionalShiftCertificates
import SchubertSandwich.Paper.RationalTargetDisplacement

/-! # Exact affine solutions at dyadic shifted centers -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming CompactIncidence

/-- Evaluate the shifted witness's center with the shared rational-cube algorithm. -/
def shiftedCubeRecord (z : List Bool) (p : ℕ) (target bits : List Bool) : RationalTargetRecord :=
  let d := coordinateDimension (inputDimension z)
  RationalTargetRecord.atDyadicCenter z p (bits.drop (shiftedGridBits d)) target
    (shiftedCubeCenterExponent d p) (shiftedCubeCenterPoint d p bits)

/-- On every polynomial-time input family the center coefficients have polynomial-time queries. -/
theorem shiftedCubeRecord_centerFP {Z T B : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) (hB : B ∈ FP) :
    RationalTargetRecord.CenterFP fun x => shiftedCubeRecord (Z x) (P x) (T x) (B x) := by
  have hd := coordinateDimension_unary (inputDimension_unary hZ)
  exact RationalTargetRecord.atDyadicCenter_centerFP hZ hP
    (shiftedCubeCenterExponent_unary hd hP) (shiftedCubeCenterPoint_mem_FP hd hP hB)

/-- The positive denominator of the affine solution in absolute cube coordinates. -/
def shiftedCubeAffineDen (z : List Bool) (p : ℕ) (target bits : List Bool) : ℤ :=
  shiftedAffineCoordinateDen (shiftedCubeCenterExponent (coordinateDimension (inputDimension z)) p)
    (shiftedCubeRecord z p target bits).displacementDen

/-- An exact numerator of the affine solution, including the center coordinate. -/
def shiftedCubeAffineNum (z : List Bool) (p : ℕ) (target bits : List Bool) (i : ℕ) : ℤ :=
  let d := coordinateDimension (inputDimension z)
  let record := shiftedCubeRecord z p target bits
  shiftedAffineCoordinateNum (shiftedCubeCenterExponent d p)
    (shiftedCubeCenterNumerator d p bits i) (record.displacementNum i) record.displacementDen

/-- The total denominator stays positive, including on inputs rejected by the inverse test. -/
theorem shiftedCubeAffineDen_pos (z : List Bool) (p : ℕ) (target bits : List Bool) :
    0 < shiftedCubeAffineDen z p target bits :=
  shiftedAffineCoordinateDen_pos _ (shiftedCubeRecord z p target bits).displacementDen_pos

/-- The rational output words represent the affine solution on a passing cube. -/
theorem shiftedCubeAffine_eq (z : List Bool) (p : ℕ) (target bits : List Bool)
    (hpass : (shiftedCubeRecord z p target bits).Pass)
    (i : Fin (coordinateDimension (inputDimension z))) :
    let record := shiftedCubeRecord z p target bits
    let Q := shiftedCubeFromWitness (coordinateDimension (inputDimension z)) p bits
    (shiftedCubeAffineNum z p target bits i : ℝ) / (shiftedCubeAffineDen z p target bits : ℝ) =
      shiftedAffineSolution Q.center record.data record.target i := by
  dsimp only [shiftedCubeAffineNum, shiftedCubeAffineDen]
  rw [shiftedAffineCoordinate_eq _ _ _ (shiftedCubeRecord z p target bits).displacementDen_pos]
  rw [Int.cast_natCast, shiftedCubeCenterNumerator_spec]
  rw [← (shiftedCubeRecord z p target bits).displacement_eq hpass i]
  rfl

/-- The absolute coordinate fractions fit a polynomial working width. -/
theorem shiftedCubeAffine_words {Z T B : List Bool → List Bool} {P I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hT : T ∈ FP) (hB : B ∈ FP) (hP : UnaryFn P) (hI : UnaryFn I) :
    let F := fun x => shiftedCubeRecord (Z x) (P x) (T x) (B x)
    let d := fun x => coordinateDimension (inputDimension (Z x))
    let W := fun x => shiftedAffineCoordinateWidth (P x + shiftedGridBits (d x) + 3)
      (F x).width (shiftedCubeCenterExponent (d x) (P x))
    let N := fun x => shiftedCubeAffineNum (Z x) (P x) (T x) (B x) (I x)
    let D := fun x => shiftedCubeAffineDen (Z x) (P x) (T x) (B x)
    WordFn W N ∧ WordFn W D ∧ (∀ x, Fits (W x) (N x)) ∧ (∀ x, Fits (W x) (D x)) := by
  dsimp only
  have hd := coordinateDimension_unary (inputDimension_unary hZ)
  have hc := shiftedCubeRecord_centerFP (T := T) hZ hP hB
  have hN := RationalTargetRecord.displacementNum_wordFn hZ hP hc hT hI
  have hD := RationalTargetRecord.displacementDen_wordFn hZ hP hc hT
  exact shiftedAffineCoordinate_words (shiftedCubeCenterNumerator_wordFn hd hP hI hB)
    hN hD (shiftedCubeCenterExponent_unary hd hP)
    (fun x => shiftedCubeCenterNumerator_fits _ _ _ _)
    (fun x => (shiftedCubeRecord (Z x) (P x) (T x) (B x)).displacementNum_fits (I x))
    (fun x => (shiftedCubeRecord (Z x) (P x) (T x) (B x)).displacementDen_fits)

end Sandwich
