import SchubertSandwich.AlgebraicAlgorithms.Algebra.DyadicFloorSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DivisionNumeratorDirectory
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DivisionCorrectionDirectory

/-! # Compact instructions for the selected divider arm and dyadic scaling -/

namespace RelativizedClasses

open Complexity

private theorem fixedScaleDivisionDirectory {q scale width : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat scale) (hw : DirectoryNat width) :
    LayerDirectory (fun x => fixedScaleDivisionSchedule (q x) (scale x) (width x)) :=
  (divisionGuessDirectory hq hs (hw.add (DirectoryNat.constant 1))).routeInto
    (correctionScheduleDirectory hq) (fun _ _ h => .copy h)

private theorem divisionScaleArmDirectory {q width j : List Bool → ℕ}
    (hq : UnaryFn q) (hw : DirectoryNat width) (hj : DirectoryNat j) :
    LayerDirectory (fun x => divisionScaleArm (q x) (width x) (j x)) := by
  let n := DirectoryNat.twoPow hq
  let both := (DirectoryNat.constant 2).mul n
  let one := DirectoryNat.constant 1
  apply (divisionScalePreparationDirectory hq hj).routeCarryAlong
    (fixedScaleDivisionDirectory hq (hj.add one) hw) one
  · intro shape layer wire hs _ hw
    exact .copy hw
  · intro shape layer wire hs _ hw
    let b := both.comp hs
    exact .conj b (b.add one)

private theorem divisionArmBankDirectory {q width : List Bool → ℕ}
    (hq : UnaryFn q) (hw : DirectoryNat width) :
    LayerDirectory (fun x => divisionArmBank (q x) (width x)) := by
  let n := DirectoryNat.twoPow hq
  let Arm := divisionScaleArmDirectory hq hw (DirectoryNat.constant 0)
  have Bank : LayerDirectory (fun x => parallelScheduleFamily
      (divisionScaleArm (q x) (width x)) (2 ^ q x) (divisionArmWidth (q x) (width x))
      (divisionArmDepth (q x) (width x))) := by
    apply parallelScheduleFamilyDirectory n Arm.width Arm.depth
    intro shape block layer wire hs hb hl hw'
    exact (divisionScaleArmDirectory (hq.comp hs) (hw.comp hs) hb).router id_mem_FP hl hw'
  unfold divisionArmBank
  apply (LayerDirectory.source ((DirectoryNat.constant 2).mul n)).routeInto Bank
  intro shape layer wire hs _ hw
  let k := hw.mod (Arm.width.comp hs)
  exact .branch (k.lt (((DirectoryNat.constant 2).mul n).comp hs)) (.copy k) (DirectoryGate.constant
    false)

/-- The schedule chooses one scale using the masked disjunction of all arms. -/
theorem parallelDivisionDirectory {q width : List Bool → ℕ} (hq : UnaryFn q) (hw : DirectoryNat
    width) :
    LayerDirectory (fun x => parallelDivisionSchedule (q x) (width x)) := by
  let n := DirectoryNat.twoPow hq
  let Arm := divisionScaleArmDirectory hq hw (DirectoryNat.constant 0)
  let W := fixedScaleDivisionDirectory hq (DirectoryNat.constant 1) hw
  have hselect : DirectoryRouter (fun shape _ wire => divisionSelectionGate (q shape) (width
    shape) wire) := by
    intro shape layer wire hs _ hi
    let m := n.comp hs
    let j := hi.mod m
    let i := hi.div m
    let offset := j.mul (Arm.width.comp hs)
    exact .conj (offset.add (W.width.comp hs)) (offset.add i)
  have stage := (divisionArmBankDirectory hq hw).routeInto ((balancedDisjunctionDirectory
    hq).replicate n)
    (route := fun shape wire => divisionSelectionGate (q shape) (width shape) wire) hselect
  apply stage.routeInto (LayerDirectory.source n)
  intro shape layer wire hs _ hi
  exact .copy (hi.mul (n.comp hs))

/-- Dyadic scaling shifts the dividend before the same exact signed division. -/
theorem scaledFloorDirectory {q width precision : List Bool → ℕ}
    (hq : UnaryFn q) (hw : DirectoryNat width) (hp : DirectoryNat precision) :
    LayerDirectory (fun x => scaledFloorSchedule (q x) (width x) (precision x)) := by
  let n := DirectoryNat.twoPow hq
  apply (LayerDirectory.source ((DirectoryNat.constant 2).mul n)).routeInto
    (parallelDivisionDirectory hq hw)
  intro shape layer wire hs _ hi
  let shift := hp.comp hs
  exact .branch (hi.lt (n.comp hs)) (.branch (shift.le hi) (.copy (hi.sub shift))
    (DirectoryGate.constant false))
    (.copy hi)

end RelativizedClasses
