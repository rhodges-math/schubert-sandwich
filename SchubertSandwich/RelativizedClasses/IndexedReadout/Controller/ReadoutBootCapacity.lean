import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutBootFrame
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutResetBudget

/-! # The first packed state and the binary reset capacity use the same packet -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Compute the active packed word from the preserved header and dimensions. -/
noncomputable def initialPackedReadoutTransform : RegisterTransform initialPackedReadoutFrame :=
  registerTransform initialPackedReadoutFrame_mem_FP

/-- Write the reset capacity without expanding it into unary. -/
noncomputable def readoutCapacityCodeTransform (coefficient exponent : ℕ) :
    RegisterTransform (readoutResetCapacityCode coefficient exponent) :=
  registerTransform (readoutResetCapacityCode_mem_FP coefficient exponent)

end RelativizedClasses
