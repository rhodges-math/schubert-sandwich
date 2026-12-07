import SchubertSandwich.RangeAvoidance.UniformCombinedCode
import SchubertSandwich.RangeAvoidance.UniformTreeFieldsFP
import SchubertSandwich.RangeAvoidance.UniformSemantics

/-!
# Uniform fields and output of the combined record

The fixed tree-prefix boundary separates both records without a delimiter. Reading the failed
reverse state and the corresponding emitted bit computes the omitted output in polynomial time.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- The first record occupies the fixed tree prefix of the paired query's record payload. -/
def combinedTreeBits (m : List Bool → ℕ) (query : List Bool) : List Bool :=
  (pairSnd query).take (failureRecordLength (m (pairFst query)) (2 * m (pairFst query) + 1))

/-- The reverse record occupies the suffix after the fixed tree boundary. -/
def combinedReverseBits (m : List Bool → ℕ) (query : List Bool) : List Bool :=
  (pairSnd query).drop (failureRecordLength (m (pairFst query)) (2 * m (pairFst query) + 1))

/-- The omitted-output extractor returns the failed reverse state followed by its emitted bit. -/
def uniformOmittedOutput (m : List Bool → ℕ) (query : List Bool) : List Bool :=
  let output := combinedFailurePair (decodeCombinedRecord (m (pairFst query)) (pairSnd query))
  output.1.val ++ [output.2]

/-- The combined length is exactly a quadratic polynomial in the state width. -/
theorem combinedRecordLength_eq (m : ℕ) : combinedRecordLength m = 3 * m ^ 2 + 9 * m + 2 := by
  unfold combinedRecordLength failureRecordLength reverseRecordLength
  ring

/-- An effective input width gives an effective combined-record length in unary. -/
theorem combinedRecordLength_unary {m : List Bool → ℕ} (hm : UnaryFn m) :
    UnaryFn fun input => combinedRecordLength (m input) := by
  apply (((UnaryFn.const 3).mul (hm.pow_const 2)).add
    ((UnaryFn.const 9).mul hm)).add (UnaryFn.const 2) |>.of_eq
  intro input
  exact (combinedRecordLength_eq (m input)).symm

/-- Reading the fixed first-record prefix is uniform polynomial-time. -/
theorem combinedTreeBits_mem_FP {m : List Bool → ℕ} (hm : UnaryFn m) :
    combinedTreeBits m ∈ FP := by
  have hw := hm.comp pairFst_mem_FP
  have hH := ((UnaryFn.const 2).mul hw).add (UnaryFn.const 1)
  exact take_mem_FP pairSnd_mem_FP (((UnaryFn.const 2).mul hH).add
    ((hH.add (UnaryFn.const 2)).mul hw))

/-- Reading the reverse-record suffix is uniform polynomial-time. -/
theorem combinedReverseBits_mem_FP {m : List Bool → ℕ} (hm : UnaryFn m) :
    combinedReverseBits m ∈ FP := by
  have hw := hm.comp pairFst_mem_FP
  have hH := ((UnaryFn.const 2).mul hw).add (UnaryFn.const 1)
  exact drop_mem_FP pairSnd_mem_FP (((UnaryFn.const 2).mul hH).add
    ((hH.add (UnaryFn.const 2)).mul hw))

/-- The two child roots used in the reverse walk are polynomial-time fixed-width fields. -/
theorem combinedChild_mem_FP {m : List Bool → ℕ} (hm : UnaryFn m) (side : Bool) :
    (fun query => (failureRootSlot (m (pairFst query)) (2 * m (pairFst query) + 1)
      (combinedTreeBits m query) (if side then 1 else 0)).val) ∈ FP := by
  have hw := hm.comp pairFst_mem_FP
  exact failureRootSlot_mem_FP hw (((UnaryFn.const 2).mul hw).add (UnaryFn.const 1))
    (combinedTreeBits_mem_FP hm) (UnaryFn.const (if side then 1 else 0))

/-- The combined omitted-output extractor is uniform polynomial-time on every raw query. -/
theorem uniformOmittedOutput_mem_FP {m : List Bool → ℕ} (hm : UnaryFn m) :
    uniformOmittedOutput m ∈ FP := by
  have hw := hm.comp pairFst_mem_FP
  have hr := combinedReverseBits_mem_FP hm
  have hstop := decodeStop_unary hw hr
  have hstate := reverseRecord_state_mem_FP hw (zeroWord_mem_FP hw) hr hstop
    (fun query => (zeroWord (m (pairFst query))).property)
  have hbit := getBit_mem_FP (combinedChild_mem_FP hm true) hstop
  exact Cobham.appendFn_mem_FP hstate hbit

/-- The extractor always has the expanding output length, including on malformed record payloads. -/
theorem uniformOmittedOutput_length (m : List Bool → ℕ) (query : List Bool) :
    (uniformOmittedOutput m query).length = m (pairFst query) + 1 := by
  have h := (combinedFailurePair
    (decodeCombinedRecord (m (pairFst query)) (pairSnd query))).1.property
  simpa only [uniformOmittedOutput, List.length_append, List.length_cons, List.length_nil]
    using congrArg (fun n => n + 1) h

/-- A valid record makes the computed output lie outside the original length-correct program. -/
theorem uniformOmittedOutput_omitted {C : List Bool → List Bool} {m : List Bool → ℕ}
    (query : List Bool)
    (houtput : ∀ word : List.Vector Bool (m (pairFst query)),
      (C (pair (pairFst query) word.val)).length = m (pairFst query) + 1)
    (hvalid : EncodedCombinedValid (uniformTransition C m (pairFst query)) (pairSnd query)) :
    ∀ word : List.Vector Bool (m (pairFst query)),
      C (pair (pairFst query) word.val) ≠ uniformOmittedOutput m query := by
  exact uniformTransition_omitted C m (pairFst query) _ houtput hvalid.omitted

/-- An exact paired input and valid record omit a raw output of the expanding program. -/
theorem uniformOmittedOutput_pair_omitted {C : List Bool → List Bool} {m : List Bool → ℕ}
    (input record : List Bool)
    (houtput : ∀ word : List.Vector Bool (m input), (C (pair input word.val)).length = m input + 1)
    (hvalid : EncodedCombinedValid (uniformTransition C m input) record) :
    ∀ word : List.Vector Bool (m input), C (pair input word.val) ≠
      uniformOmittedOutput m (pair input record) := by
  have hfields (q x bits : List Bool) (hx : pairFst q = x) (hb : pairSnd q = bits)
      (hsize : ∀ word : List.Vector Bool (m x), (C (pair x word.val)).length = m x + 1)
      (hv : EncodedCombinedValid (uniformTransition C m x) bits) :
      ∀ word : List.Vector Bool (m x), C (pair x word.val) ≠ uniformOmittedOutput m q := by
    subst x
    subst bits
    exact uniformOmittedOutput_omitted q hsize hv
  exact hfields (pair input record) input record (pairFst_pair _ _) (pairSnd_pair _ _)
    houtput hvalid

end RangeAvoidance
