import SchubertSandwich.Permanents.SignedPermanentModulusFP
import SchubertSandwich.RelativizedClasses.Metric

/-! # One exact query for a signed permanent

The low digits of the answer represent the signed permanent modulo the chosen power
of two. Their highest bit gives its sign, and the digits recover a nonnegative result.
-/

namespace Permanents

open Complexity Encodings LinearProgramming RelativizedClasses

/-- Read precisely the residue digits of the binary answer. -/
def signedModulusAnswer (wire : List Bool) : List Bool :=
  word (signedModulusExponent (pairFst wire)) (Nat.fromBitsLE (pairSnd wire) : ℤ)

private theorem signedModulusAnswer_mem_FP : signedModulusAnswer ∈ FP := by
  have hE := signedModulusExponent_unary.comp pairFst_mem_FP
  have hW := hE.add (UnaryFn.length pairSnd_mem_FP)
  have hword := binaryValue_wordFn hW pairSnd_mem_FP fun _ => Nat.le_add_left _ _
  exact hword.narrow hE fun _ => Nat.le_add_right _ _

/-- Interpret the residue symmetrically and return the nonnegative part in binary. -/
def signedModulusFinish (wire : List Bool) : List Bool :=
  let answer := signedModulusAnswer wire
  if msb answer then (0 : ℕ).bits else (Complexity.binValLE answer).bits

/-- Symmetric residue postprocessing of the sole answer is polynomial-time. -/
theorem signedModulusFinish_mem_FP : signedModulusFinish ∈ FP :=
  FPPred.ite_mem_FP (FPPred.of_flag (msb_mem_FP signedModulusAnswer_mem_FP))
    (constFn_mem_FP (0 : ℕ).bits) (binaryValue_bits_mem_FP signedModulusAnswer_mem_FP)

private theorem signedModulusFinish_correct (code : List Bool) :
    signedModulusFinish (pair code (binaryCountCode (perm01 (signedModulusQuery code)))) =
      binaryCountCode (signedPermanent code) := by
  unfold signedModulusFinish signedModulusAnswer
  simp only [pairFst_pair, pairSnd_pair, fromBitsLE_binaryCountCode, signedModulusQuery_correct,
    signedModulusEntries_permanent_word]
  let a := Matrix.permanent (signedMatrixEntries code)
  let E := signedModulusExponent code
  have hfit : Fits E a := signedPermanent_fits_modulus code
  change (if msb (word E a) = true then (0 : ℕ).bits else
    (Complexity.binValLE (word E a)).bits) = a.toNat.bits
  by_cases h : a < 0
  · simp only [msb_word hfit, decide_eq_true_eq, h, ite_true, Int.toNat_of_nonpos h.le]
  · simp only [msb_word hfit, decide_eq_true_eq, h, ite_false]
    have hdecode := wordInt_word hfit
    simp only [wordInt, msb_word hfit, decide_eq_true_eq, h, ite_false] at hdecode
    apply congrArg Nat.bits
    simpa only [Int.toNat_natCast] using congrArg Int.toNat hdecode

/-- A signed permanent uses a single exact zero-one permanent query and symmetric decoding. -/
def signedPermanentMetricReduction : MetricReduction signedPermanent perm01 where
  query := signedModulusQuery
  finish := signedModulusFinish
  query_mem_FP := signedModulusQuery_mem_FP
  finish_mem_FP := signedModulusFinish_mem_FP
  correct := signedModulusFinish_correct

end Permanents
