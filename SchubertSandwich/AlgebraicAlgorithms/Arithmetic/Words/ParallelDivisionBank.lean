import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.DivisionScaleArms
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelScheduleFamily

/-! # Broadcast and execution of the divider's scale arms -/

namespace RelativizedClasses

/-- Scale arms reserve a common width. -/
def divisionArmWidth (q width : ℕ) : ℕ := (divisionScaleArm q width 0).width

/-- Scale arms have a common depth. -/
def divisionArmDepth (q width : ℕ) : ℕ := (divisionScaleArm q width 0).depth

/-- Varying the static scale leaves every reserved wire address in the same range. -/
theorem divisionScaleArm_width_eq (q width j : ℕ) :
    (divisionScaleArm q width j).width = divisionArmWidth q width := rfl

/-- Varying the static scale leaves the number of layers fixed. -/
theorem divisionScaleArm_depth_eq (q width j : ℕ) :
    (divisionScaleArm q width j).depth = divisionArmDepth q width := rfl

/-- The final extra register follows the fixed-scale computation. -/
def divisionArmSelectorIndex (q width : ℕ) : ℕ := (fixedScaleDivisionSchedule q 1 width).width

/-- The selector position is a valid arm wire. -/
theorem divisionArmSelectorIndex_lt (q width : ℕ) :
    divisionArmSelectorIndex q width < divisionArmWidth q width := by
  have h : divisionArmSelectorIndex q width + 1 ≤ divisionArmWidth q width := le_max_right _ _
  exact (Nat.lt_succ_self _).trans_le h

/-- The arithmetic result prefix fits in every arm. -/
theorem divisionArmResultCount_le (q width : ℕ) : 2 ^ q ≤ divisionArmWidth q width :=
  (fixedScaleDivisionSchedule q 1 width).resultCount_le.trans (divisionArmSelectorIndex_lt _ _).le

private def divisionArmFamily (q width : ℕ) : LayerSchedule :=
  parallelScheduleFamily (divisionScaleArm q width) (2 ^ q)
    (divisionArmWidth q width) (divisionArmDepth q width)

private def divisionArmBroadcastGate (q width wire : ℕ) : AddressedGate :=
  let k := wire % divisionArmWidth q width
  if k < 2 * 2 ^ q then .copy k else .constant false

/-- Broadcast the two input words to every scale arm. -/
def divisionArmBank (q width : ℕ) : LayerSchedule :=
  (bitSource (2 * 2 ^ q)).routeInto (divisionArmFamily q width) (divisionArmBroadcastGate q width)

/-- Each bank result agrees with the corresponding individual arm. -/
theorem divisionArmBank_contents {q width : ℕ} (input : Fin (2 * 2 ^ q) → Bool)
    (j : Fin (2 ^ q)) (k : Fin (divisionArmWidth q width)) :
    (divisionArmBank q width).contents input (divisionArmBank q width).depth
        (j.val * divisionArmWidth q width + k.val) =
      (divisionScaleArm q width j.val).contents input (divisionScaleArm q width j.val).depth
        k.val := by
  let n := 2 ^ q
  let W := divisionArmWidth q width
  let B := divisionArmFamily q width
  let args := fun _ : Fin n => input
  let next := fun i : Fin B.literalCount =>
    (divisionArmBroadcastGate q width i.val).eval ((bitSource (2 * n)).contents input 0)
  have hp : next = parallelScheduleInputs (family := divisionScaleArm q width) (width :=
    W) args := by
    funext i
    change (if i.val % W < 2 * n then AddressedGate.copy (i.val % W)
      else AddressedGate.constant false).eval ((bitSource (2 * n)).contents input 0) =
      (divisionScaleArm q width (i.val / W)).contents input 0 (i.val % W)
    by_cases hi : i.val % W < 2 * n
    · rw [ite_eq_left hi, AddressedGate.eval, bitSource_contents input ⟨i.val % W, hi⟩]
      change _ = (if h : i.val % W < 2 * n then input ⟨i.val % W, h⟩ else false)
      rw [dite_eq_left hi]
    · rw [ite_eq_right hi, AddressedGate.eval]
      change false = (if h : i.val % W < 2 * n then input ⟨i.val % W, h⟩ else false)
      rw [dite_eq_right hi]
  unfold divisionArmBank
  rw [LayerSchedule.routeInto_contents]
  change B.contents next B.depth _ = _
  rw [hp]
  have h := parallelScheduleFamily_contents (family := divisionScaleArm q width)
    (width := W) (depth := divisionArmDepth q width)
    (fun j => divisionScaleArm_width_eq q width j.val) (fun j => divisionScaleArm_depth_eq
      q width j.val)
    args (divisionArmDepth q width) j k
  exact h

end RelativizedClasses
