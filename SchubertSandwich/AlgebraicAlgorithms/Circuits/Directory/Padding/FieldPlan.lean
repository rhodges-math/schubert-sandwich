import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padding.Fields

/-! # The compact setup shared by both padded directory responses -/

namespace RelativizedClasses

open Complexity

/-- Five fields suffice for both the padded dimensions and the range test. -/
noncomputable def paddedDirectoryField {family : List Bool → LayerSchedule} (h : LayerDirectory
    family)
    (i : Fin 5) : ArithmeticFieldSpec :=
  if i = 0 then makeArithmeticField (fun shape => (directoryPaddingBase family shape).bits)
      h.paddingBase_mem_FP false
  else if i = 1 then makeArithmeticField (fun shape => directoryDimensionsPrefix (family shape))
      h.dimensionsPrefix_mem_FP false
  else if i = 2 then makeArithmeticField (fun shape => (family shape).width.bits) h.width false
  else if i = 3 then makeArithmeticField (fun shape => (family shape).width.size.bits)
    h.width.size true
  else makeArithmeticField (fun _ => [true]) (constFn_mem_FP _) false

/-- Their exact register words are independent of the padded wire address. -/
def paddedDirectoryFieldWord (family : List Bool → LayerSchedule) (shape : List Bool) (i : Fin 5) :
    List Bool :=
  if i = 0 then (directoryPaddingBase family shape).bits
  else if i = 1 then directoryDimensionsPrefix (family shape)
  else if i = 2 then (family shape).width.bits
  else if i = 3 then directoryOldWidthClock family shape
  else [true]

/-- The finite field plan computes the original dimensions and width cutoff precisely. -/
theorem paddedDirectoryField_output {family : List Bool → LayerSchedule} (h : LayerDirectory family)
    (shape : List Bool) (i : Fin 5) :
    (paddedDirectoryField h i).output shape = paddedDirectoryFieldWord family shape i := by
  fin_cases i <;> simp [paddedDirectoryField, paddedDirectoryFieldWord, ArithmeticFieldSpec.output,
    makeArithmeticField, directoryOldWidthClock, Nat.fromBitsLE_bits]

/-- The one additional dimensions field expands a power from the binary base. -/
noncomputable def paddedDirectoryExponentField (power : ℕ) : ArithmeticFieldSpec :=
  makeArithmeticField (directoryPaddingPower power) (directoryPaddingPower_mem_FP power) true

/-- Only the unary width clock has the full padded address length. -/
theorem paddedDirectoryExponentField_output (power base : ℕ) :
    (paddedDirectoryExponentField power).output base.bits =
      List.replicate (base ^ (power + 1)) true := by
  simp [paddedDirectoryExponentField, ArithmeticFieldSpec.output, makeArithmeticField,
    directoryPaddingPower, Nat.fromBitsLE_bits]

end RelativizedClasses
