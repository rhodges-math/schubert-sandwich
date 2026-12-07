import SchubertSandwich.Encodings.FixedFields
import SchubertSandwich.Paper.InputWordData

/-! # Bounded binary words for crossing-chain simulation

Each step has two unsigned fields. The state is a vector of the same width, with one
word for each permutation value. A transposition moves words without changing the
state length.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming

/-- The first or second endpoint decoded at a cut, capped by the rank. -/
def pathEndpoint (n : ℕ) (witness : List Bool) (cut offset : ℕ) : ℕ :=
  min (fixedFieldValue n witness (2 * cut + offset)) n

/-- Decoding either endpoint stays polynomial-time even on malformed fields. -/
theorem pathEndpoint_unary {N C O : List Bool → ℕ} {B : List Bool → List Bool}
    (hN : UnaryFn N) (hB : B ∈ FP) (hC : UnaryFn C) (hO : UnaryFn O) :
    UnaryFn (fun z => pathEndpoint (N z) (B z) (C z) (O z)) := by
  have hindex := ((UnaryFn.const 2).mul hC).add hO
  exact (UnaryFn.fromBitsLE_min (blockOf_mem_FP hN hB hindex) hN).of_eq fun z => by
    rw [pathEndpoint, fixedFieldValue, LinearProgramming.binValLE_eq_fromBitsLE]

/-- The source index of a position after a transposition of two indices. -/
def transposedIndex (p q i : ℕ) : ℕ :=
  if i = p then q else if i = q then p else i

private theorem transposedIndex_unary {P Q I : List Bool → ℕ} (hP : UnaryFn P)
    (hQ : UnaryFn Q) (hI : UnaryFn I) : UnaryFn (fun z => transposedIndex (P z) (Q z) (I z)) :=
  UnaryFn.ite (FPPred.eq hI hP) hQ (UnaryFn.ite (FPPred.eq hI hQ) hP hI)

/-- Reorder the fixed-width representation by swapping the two specified positions. -/
def transposePathWords (rank p q : ℕ) (state : List Bool) : List Bool :=
  (List.range rank).flatMap (fun i => blockOf rank state (transposedIndex p q i))

/-- A transposition writes one fixed-width word per position. -/
theorem length_transposePathWords (rank p q : ℕ) (state : List Bool) :
    (transposePathWords rank p q state).length = rank * rank :=
  length_flatMap_range_const rank rank _ (fun _ => length_blockOf _ _ _)

/-- Reading and writing the transposed words is polynomial-time. -/
theorem transposePathWords_mem_FP {N P Q : List Bool → ℕ} {X : List Bool → List Bool}
    (hN : UnaryFn N) (hP : UnaryFn P) (hQ : UnaryFn Q) (hX : X ∈ FP) :
    (fun z => transposePathWords (N z) (P z) (Q z) (X z)) ∈ FP :=
  flatMap_range_mem_FP' hN
    (blockOf_mem_FP (hN.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hX)
      (transposedIndex_unary (hP.comp pairFst_mem_FP) (hQ.comp pairFst_mem_FP) UnaryFn.index))

/-- Read one natural entry of a path state with the same cap as the input permutation. -/
def pathWordValue (rank : ℕ) (state : List Bool) (i : ℕ) : ℕ :=
  min (binValLE (blockOf rank state i)) rank

/-- Reading one path-state value is polynomial-time in unary. -/
theorem pathWordValue_unary {N I : List Bool → ℕ} {X : List Bool → List Bool}
    (hN : UnaryFn N) (hX : X ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => pathWordValue (N z) (X z) (I z)) :=
  (UnaryFn.fromBitsLE_min (blockOf_mem_FP hN hX hI) hN).of_eq fun z => by
    rw [pathWordValue, LinearProgramming.binValLE_eq_fromBitsLE]

/-- Materialize one of the input permutations as the initial or target vector. -/
def pathInputWords (z : List Bool) (component : ℕ) : List Bool :=
  let n := inputDimension z
  vecStr n (fun i => (boundedTripleEntry n component i z : ℤ)) n

/-- The materialized input has the fixed state length. -/
theorem length_pathInputWords (z : List Bool) (component : ℕ) :
    (pathInputWords z component).length = inputDimension z * inputDimension z :=
  length_vecStr _ _ _

/-- Materializing a selected input permutation is polynomial-time. -/
theorem pathInputWords_mem_FP {Z : List Bool → List Bool} {C : List Bool → ℕ}
    (hZ : Z ∈ FP) (hC : UnaryFn C) : (fun z => pathInputWords (Z z) (C z)) ∈ FP := by
  have hN := inputDimension_unary hZ
  have hN' := hN.comp pairFst_mem_FP
  exact vecStr_mem_FP hN (WordFn.ofNat hN'
    (boundedTripleEntry_unary (mem_FP_comp pairFst_mem_FP hZ) hN'
      (hC.comp pairFst_mem_FP) UnaryFn.index))

end Sandwich
