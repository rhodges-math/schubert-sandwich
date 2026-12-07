import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.StepSchedule
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.RemainingVariables
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Renegar

/-! # Static dimensions and budgets for every projection stage -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- At a fixed stage the word exponent covers the integer moment index. -/
theorem renegarProjectionStage_momentCount (limit stage : ℕ) (hStage : stage ≤ limit)
    (shape : RealQEShape) :
    6 * (renegarAugmentedParameters limit shape stage).tests + 3 ≤
      2 ^ renegarSturmWordExponent limit shape := by
  let t := renegarBlockScale shape
  let C := t ^ renegarAugmentedPower stage
  let E := renegarAugmentedProjectionExponent limit shape
  let q := renegarSturmWordExponent limit shape
  have hCount : (renegarAugmentedParameters limit shape stage).tests ≤ 2 ^ C :=
    (renegarAugmentedParameters_shapeCaps limit stage shape).1
  have hPower : renegarAugmentedPower stage ≤ renegarAugmentedPower (limit + 1) := by
    unfold renegarAugmentedPower
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (hStage.trans (Nat.le_succ _)))) _
  have hCE : C ≤ E := Nat.pow_le_pow_right (by
    exact (show 0 < 3 by decide).trans_le (renegarBlockScale_three_le shape)) hPower
  have hA : E ≤ renegarSturmAddressBudget limit shape := by
    unfold renegarSturmAddressBudget
    exact (Nat.le_add_left E _).trans (Nat.le_add_right _ _)
  have hCQ : C + 4 ≤ q := by
    have h := hCE.trans hA
    change C + 4 ≤ 6 * renegarSturmAddressBudget limit shape + 9
    omega
  calc
    6 * (renegarAugmentedParameters limit shape stage).tests + 3 ≤ 6 * 2 ^ C + 3 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hCount) _
    _ ≤ 2 ^ (C + 4) := by
      rw [pow_add]
      norm_num
      have h := Nat.two_pow_pos C
      omega
    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hCQ

/-- Run a single projection with the degree and coefficient budgets fixed by the input shape. -/
noncomputable def renegarProjectionStage (S : LayerSchedule) (shape : RealQEShape)
    (limit stage workspace clock : ℕ) : LayerSchedule :=
  let p := renegarAugmentedParameters limit shape stage
  let q := renegarSturmWordExponent limit shape
  let base := renegarSturmRadix limit shape
  let earlier := quantifiedVariableCount (renegarRemainingBlocks shape (stage + 1))
  let fiber := renegarBlockWidthFromRight shape stage
  let t := renegarBlockScale shape
  renegarProjectionStepSchedule S q base earlier fiber p.tests p.evenDegree t
    (t ^ renegarAugmentedPower stage + 2) p.weight workspace clock (renegarImportRetained shape)

/-- The expanded shape gives the binary size of the retained input segment. -/
theorem qeExpandedRetained_directory (limit : ℕ) :
    DirectoryNat (fun x => renegarImportRetained (qeExpandedShape limit x)) :=
  (((DirectoryNat.ofUnary (qeExpandedAtoms_unary limit)).mul (.constant 3)).add
    (qeExpandedSyntaxLength_directory limit))

/-- A single column reads the fiber-first reversal of the shared coefficient bank. -/
noncomputable def renegarProjectionStageWorker (S : LayerSchedule) (shape : RealQEShape)
    (limit stage ordinal : ℕ) : LayerSchedule :=
  let p := renegarAugmentedParameters limit shape stage
  let q := renegarSturmWordExponent limit shape
  let base := renegarSturmRadix limit shape
  let earlier := quantifiedVariableCount (renegarRemainingBlocks shape (stage + 1))
  let n := renegarBlockWidthFromRight shape stage
  let t := renegarBlockScale shape
  let A := lastBlockCoefficientBank (bitSource S.width) q base earlier n p.tests
  augmentedProjectionColumnWorker (bitSource A.width) q n (earlier + 1) p.tests p.evenDegree base t
    (t ^ renegarAugmentedPower stage + 2) p.weight ordinal

/-- The projection circuit directory is computable from the shape packet and column address. -/
theorem renegarProjectionStageWorker_directory {S : List Bool → LayerSchedule}
    (hS : LayerDirectory S)
    (limit stage : ℕ) (hStage : stage ≤ limit)
    {shape : List Bool → List Bool} (hShape : shape ∈ FP)
    {ordinal : List Bool → ℕ} (hi : DirectoryNat ordinal) :
    LayerDirectory (fun x => renegarProjectionStageWorker (S x) (qeExpandedShape limit (shape x))
      limit stage (ordinal x)) := by
  let p := renegarAugmentedParameters_directory limit stage
  let m := p.1.comp hShape
  let d := p.evenDegree.comp hShape
  let W := p.2.2.comp hShape
  let q := (qeExpandedSturmWordExponent_unary limit).comp hShape
  let base := (qeExpandedSturmRadix_field limit).comp hShape
  let earlier := (qeExpandedRemainingVariables_unary limit (stage + 1)).comp hShape
  let n := (qeExpandedWidthFromRight_unary limit stage).comp hShape
  let t := (qeExpandedBlockScale_unary limit).comp hShape
  let L := (t.pow_const (renegarAugmentedPower stage)).add (.const 2)
  let A := lastBlockCoefficientBank_directory (LayerDirectory.source hS.width) q base earlier n m
  exact augmentedColumnWorker_directory (LayerDirectory.source A.width) q n (earlier.add (.const 1))
    m d base t L W hi q (fun x =>
      renegarProjectionStage_momentCount limit stage hStage (qeExpandedShape limit (shape x)))

/-- The shape, source schedule and resource directories determine the whole projection stage
directory. -/
theorem renegarProjectionStage_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {workspace clock : List Bool → ℕ} (hWork : DirectoryNat workspace) (hClock : DirectoryNat clock)
    (limit stage : ℕ) (hStage : stage ≤ limit) :
    LayerDirectory (fun x => renegarProjectionStage (S x) (qeExpandedShape limit x)
      limit stage (workspace x) (clock x)) := by
  let p := renegarAugmentedParameters_directory limit stage
  let q := qeExpandedSturmWordExponent_unary limit
  let hBase := qeExpandedSturmRadix_field limit
  let earlier := qeExpandedRemainingVariables_unary limit (stage + 1)
  let n := qeExpandedWidthFromRight_unary limit stage
  let t := qeExpandedBlockScale_unary limit
  let L := (t.pow_const (renegarAugmentedPower stage)).add (.const 2)
  exact renegarProjectionStepSchedule_directory hS q hBase earlier n p.1 p.evenDegree
    t L p.2.2 hWork hClock (qeExpandedRetained_directory limit) q
    (fun x => renegarProjectionStage_momentCount limit stage hStage (qeExpandedShape limit x))

end RelativizedClasses
