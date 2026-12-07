import SchubertSandwich.Paper.DyadicPointEvaluation
import SchubertSandwich.Encodings.UnaryEncoding

/-!
# A closed polynomial-time program for general dyadic matrix jets

The wire contains the permutation triple, dyadic exponent, requested accuracy, signed point
list and three unary scalar-query indices. Canonical words and the arithmetic budget are
computed internally; the output is a pair of fitting signed rational words.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming

/-- Drop a fixed number of right-associated evaluator argument fields. -/
def dyadicArgumentTail : ℕ → List Bool → List Bool
  | 0, z => z
  | k + 1, z => pairSnd (dyadicArgumentTail k z)

/-- Read one ordinary field of the shared matrix/coordinate/marker evaluator wire. -/
def dyadicArgumentField (k : ℕ) (z : List Bool) : List Bool := pairFst (dyadicArgumentTail k z)

/-- Every fixed argument suffix is read in polynomial time. -/
theorem dyadicArgumentTail_mem_FP (k : ℕ) : dyadicArgumentTail k ∈ FP := by
  induction k with
  | zero => exact id_mem_FP
  | succ k hk => exact mem_FP_comp hk pairSnd_mem_FP

/-- Every fixed shared-wire field is read in polynomial time. -/
theorem dyadicArgumentField_mem_FP (k : ℕ) : dyadicArgumentField k ∈ FP :=
  mem_FP_comp (dyadicArgumentTail_mem_FP k) pairFst_mem_FP

/-- A polynomial precision guard absorbs full Euclidean matrix, linear and bilinear errors. -/
def dyadicJetPrecision (n accuracy : ℕ) : ℕ :=
  accuracy + 4 * coordinateDimension n + 4 * n + 16


/-- The general dyadic evaluator uses only ordinary input data and unary query parameters. -/
def dyadicEvaluationCode (triple : List Bool) (exponent accuracy : ℕ) (point : List Bool)
    (component row col : ℕ) : List Bool :=
  pair triple (pair (unaryList exponent) (pair (unaryList accuracy)
    (pair point (pair (unaryList component) (pair (unaryList row) (unaryList col))))))

/-- The rational-output program for a real or imaginary framed matrix jet entry. -/
def dyadicEvaluationProgram (imag third : Bool) (z : List Bool) : List Bool :=
  dyadicPointEntryWords imag third (dyadicArgumentField 0 z) (dyadicArgumentField 1 z).length
    (dyadicArgumentField 2 z).length
    (dyadicPointBitBudget (dyadicArgumentField 1 z).length (dyadicArgumentField 3 z))
    (dyadicArgumentField 3 z) (dyadicArgumentField 4 z).length (dyadicArgumentField 5 z).length
    (dyadicArgumentTail 6 z).length

/-- Both real/imaginary target-stream programs belong to FP on all raw input strings. -/
theorem dyadicEvaluationProgram_mem_FP (imag third : Bool) :
    dyadicEvaluationProgram imag third ∈ FP :=
  dyadicPointWords_mem_FP imag third
    (dyadicArgumentField_mem_FP 0) (dyadicArgumentField_mem_FP 3)
    (UnaryFn.length (dyadicArgumentField_mem_FP 1)) (UnaryFn.length (dyadicArgumentField_mem_FP 2))
    (UnaryFn.length (dyadicArgumentField_mem_FP 4)) (UnaryFn.length (dyadicArgumentField_mem_FP 5))
    (UnaryFn.length (dyadicArgumentTail_mem_FP 6))

/-- The wire program evaluates exactly the requested point and matrix-jet component. -/
theorem dyadicEvaluationProgram_code (imag third : Bool) (triple : List Bool)
    (exponent accuracy : ℕ) (point : List Bool) (component row col : ℕ) :
    dyadicEvaluationProgram imag third
      (dyadicEvaluationCode triple exponent accuracy point component row col) =
        dyadicPointEntryWords imag third triple exponent accuracy
          (dyadicPointBitBudget exponent point) point component row col := by
  simp only [dyadicEvaluationProgram, dyadicEvaluationCode, dyadicArgumentField, dyadicArgumentTail,
    pairFst_pair, pairSnd_pair, unaryList, List.length_replicate]

end Sandwich
