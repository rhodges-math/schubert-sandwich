import SchubertSandwich.Permanents.MatrixEncoding
import SchubertSandwich.Encodings.FixedFields
import SchubertSandwich.RelativizedClasses.DecisionBridge

/-! # Polynomial-time verification of a zero-one matching

A witness gives one rank-width column field per row. The verifier checks that
all columns are in range and distinct, and that each selected entry is true.
-/

namespace Permanents

open Complexity Encodings LinearProgramming RelativizedClasses

/-- Read a proposed matching column, capped at the square dimension. -/
def matchingColumn (n : ℕ) (witness : List Bool) (row : ℕ) : ℕ :=
  min (fixedFieldValue n witness row) n

private theorem matchingColumn_unary {N I : List Bool → ℕ} {B : List Bool → List Bool}
    (hN : UnaryFn N) (hB : B ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => matchingColumn (N z) (B z) (I z)) :=
  (UnaryFn.fromBitsLE_min (blockOf_mem_FP hN hB hI) hN).of_eq fun z => by
    rw [matchingColumn, fixedFieldValue, LinearProgramming.binValLE_eq_fromBitsLE]

/-- The witness gives exactly the in-range edges of a matching using every row. -/
def matchingCheck (code witness : List Bool) : Prop :=
  let n := matrixOrder code
  let col := matchingColumn n witness
  witness.length = n * n ∧
    (∀ i < n, col i < n ∧ matrixBit code i (col i) = true) ∧
    ∀ i < n, ∀ j < n, col i = col j → i = j

private theorem matchingRows_fpPred :
    FPPred (fun a => ∀ i < matrixOrder (pairFst a),
      matchingColumn (matrixOrder (pairFst a)) (pairSnd a) i < matrixOrder (pairFst a) ∧
      matrixBit (pairFst a) i (matchingColumn (matrixOrder (pairFst a)) (pairSnd a) i) = true) := by
  have hn := matrixOrder_unary.comp pairFst_mem_FP
  have hcode := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hw := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hcol := matchingColumn_unary (hn.comp pairFst_mem_FP) hw UnaryFn.index
  have hbit := FPPred.of_flag (matrixBit_mem_FP hcode UnaryFn.index hcol)
  apply (FPPred.forall_lt hn ((FPPred.lt hcol (hn.comp pairFst_mem_FP)).and hbit)).of_iff
  intro a
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

private theorem matchingDistinct_fpPred :
    FPPred (fun a =>
      let n := matrixOrder (pairFst a)
      let col := matchingColumn n (pairSnd a)
      ∀ i < n, ∀ j < n, col i = col j → i = j) := by
  have hn := matrixOrder_unary.comp pairFst_mem_FP
  have hn' := hn.comp pairFst_mem_FP
  have hn'' := hn'.comp pairFst_mem_FP
  have hbits := mem_FP_comp ctx₂_mem_FP pairSnd_mem_FP
  have hi := UnaryFn.index.comp pairFst_mem_FP
  have hj := UnaryFn.index
  have hci := matchingColumn_unary hn'' hbits hi
  have hcj := matchingColumn_unary hn'' hbits hj
  have htest := (FPPred.eq hci hcj).not.or (FPPred.eq hi hj)
  apply (FPPred.forall_lt hn (FPPred.forall_lt hn' htest)).of_iff
  intro a
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate,
    ← imp_iff_not_or]

/-- The matching check is decidable in polynomial time. -/
theorem matchingCheck_fpPred : FPPred (fun a => matchingCheck (pairFst a) (pairSnd a)) :=
  let hn := matrixOrder_unary.comp pairFst_mem_FP
  ((FPPred.eq (UnaryFn.length pairSnd_mem_FP) (hn.mul hn)).and
    (matchingRows_fpPred.and matchingDistinct_fpPred)).of_iff fun _ => Iff.rfl

/-- Malformed matrix inputs are rejected before checking the matching. -/
def permanentMatchingVerifier : Language :=
  {a | MatrixCodeValid (pairFst a) ∧ matchingCheck (pairFst a) (pairSnd a)}

/-- The verifier for matching witnesses is a language in P. -/
theorem permanentMatchingVerifier_mem_P : permanentMatchingVerifier ∈ P :=
  mem_P_of_fpPred ((matrixCodeValid_fpPred.comp pairFst_mem_FP).and matchingCheck_fpPred
    |>.of_iff fun _ => Iff.rfl)

end Permanents
