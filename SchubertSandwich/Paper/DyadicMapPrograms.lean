import SchubertSandwich.Paper.DyadicMapEvaluation
import SchubertSandwich.Paper.DyadicEvaluationProgram

/-!
# Closed uniform programs for all coordinate and marker jet outputs

Both programs read the same dyadic evaluator wire as the matrix-entry programs.
They compute the binary budget from the signed point code and retain the declared dyadic
exponent. Every canonical word, scalar entry and assembled jet output is computed internally.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming

/-- The rational-output program for any coordinate-map jet component. -/
def dyadicCoordinateProgram (z : List Bool) : List Bool :=
  dyadicCoordinateWords (dyadicArgumentField 0 z) (dyadicArgumentField 1 z).length
    (dyadicArgumentField 2 z).length
    (dyadicPointBitBudget (dyadicArgumentField 1 z).length (dyadicArgumentField 3 z))
    (dyadicArgumentField 3 z) (dyadicArgumentField 4 z).length (dyadicArgumentField 5 z).length

/-- The rational-output program for any branch-marker jet component. -/
def dyadicMarkerProgram (z : List Bool) : List Bool :=
  dyadicMarkerWords (dyadicArgumentField 0 z) (dyadicArgumentField 1 z).length
    (dyadicArgumentField 2 z).length
    (dyadicPointBitBudget (dyadicArgumentField 1 z).length (dyadicArgumentField 3 z))
    (dyadicArgumentField 3 z) (dyadicArgumentField 4 z).length

/-- The coordinate-map jet program belongs to FP on all raw strings. -/
theorem dyadicCoordinateProgram_mem_FP : dyadicCoordinateProgram ∈ FP :=
  dyadicCoordinateWords_mem_FP (dyadicArgumentField_mem_FP 0) (dyadicArgumentField_mem_FP 3)
    (UnaryFn.length (dyadicArgumentField_mem_FP 1))
    (UnaryFn.length (dyadicArgumentField_mem_FP 2))
    (dyadicPointBitBudget_unary (UnaryFn.length (dyadicArgumentField_mem_FP 1))
      (dyadicArgumentField_mem_FP 3))
    (UnaryFn.length (dyadicArgumentField_mem_FP 4))
    (UnaryFn.length (dyadicArgumentField_mem_FP 5)) (fun _ => Nat.le_max_left _ _)

/-- The branch-marker jet program belongs to FP on all raw strings. -/
theorem dyadicMarkerProgram_mem_FP : dyadicMarkerProgram ∈ FP :=
  dyadicMarkerWords_mem_FP (dyadicArgumentField_mem_FP 0) (dyadicArgumentField_mem_FP 3)
    (UnaryFn.length (dyadicArgumentField_mem_FP 1))
    (UnaryFn.length (dyadicArgumentField_mem_FP 2))
    (dyadicPointBitBudget_unary (UnaryFn.length (dyadicArgumentField_mem_FP 1))
      (dyadicArgumentField_mem_FP 3))
    (UnaryFn.length (dyadicArgumentField_mem_FP 4)) (fun _ => Nat.le_max_left _ _)

/-- The shared input wire selects exactly the requested coordinate jet component. -/
theorem dyadicCoordinateProgram_code (triple : List Bool) (exponent accuracy : ℕ)
    (point : List Bool) (component row col : ℕ) :
    dyadicCoordinateProgram
      (dyadicEvaluationCode triple exponent accuracy point component row col) =
      dyadicCoordinateWords triple exponent accuracy (dyadicPointBitBudget exponent point)
        point component row := by
  simp only [dyadicCoordinateProgram, dyadicEvaluationCode, dyadicArgumentField,
    dyadicArgumentTail, pairFst_pair, pairSnd_pair, unaryList, List.length_replicate]

/-- The shared input wire selects exactly the requested marker jet component. -/
theorem dyadicMarkerProgram_code (triple : List Bool) (exponent accuracy : ℕ)
    (point : List Bool) (component row col : ℕ) :
    dyadicMarkerProgram (dyadicEvaluationCode triple exponent accuracy point component row col) =
      dyadicMarkerWords triple exponent accuracy (dyadicPointBitBudget exponent point)
        point component := by
  simp only [dyadicMarkerProgram, dyadicEvaluationCode, dyadicArgumentField,
    dyadicArgumentTail, pairFst_pair, pairSnd_pair, unaryList, List.length_replicate]

end Sandwich
