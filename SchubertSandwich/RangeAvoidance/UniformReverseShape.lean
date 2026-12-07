import SchubertSandwich.RangeAvoidance.Refutation
import SchubertSandwich.RangeAvoidance.UniformRecordFP

/-!
# Polynomial-time shape checks for reverse traces

The decoder fixes the number and width of state slots. Checking the initial state, bounded stop,
and zero padding therefore requires only equality of strings and a bounded deterministic loop.
-/

namespace RangeAvoidance

open Complexity

/-- Shape of a decoded record is equivalent to bounded comparisons of its raw state fields. -/
theorem reverseRecordShape_bits_iff {m : ℕ} (padding state bits : List.Vector Bool m)
    (code : List Bool) :
    ReverseRecordShape padding state bits.val (decodeReverseRecord m code) ↔
      decodeStop m code < m ∧ reverseStateBits m padding.val code 0 = state.val ∧
        ∀ i < m + 1, decodeStop m code < i →
          reverseStateBits m padding.val code i = padding.val := by
  constructor
  · rintro ⟨_, hstop, hinitial, hpadding⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [decodeReverseRecord, bits.property] using hstop
    · rw [reverseStateBits_eq, hinitial]
    · intro i hi hafter
      rw [reverseStateBits_eq, hpadding i (by simpa only [bits.property] using hi) hafter]
  · rintro ⟨hstop, hinitial, hpadding⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [decodeReverseRecord_length, bits.property]
    · simpa only [decodeReverseRecord, bits.property] using hstop
    · apply List.Vector.toList_injective
      exact (reverseStateBits_eq padding code 0).symm.trans hinitial
    · intro i hi hafter
      apply List.Vector.toList_injective
      exact (reverseStateBits_eq padding code i).symm.trans
        (hpadding i (by simpa only [bits.property] using hi) hafter)

/-- Shape checking of uniform decoded reverse records is polynomial-time. -/
theorem reverseRecordShape_fpPred {width : List Bool → ℕ}
    {padding state bits code : List Bool → List Bool} (hwidth : UnaryFn width)
    (hpadding : padding ∈ FP) (hstate : state ∈ FP) (hcode : code ∈ FP)
    (hpaddingLength : ∀ z, (padding z).length = width z)
    (hstateLength : ∀ z, (state z).length = width z)
    (hbitsLength : ∀ z, (bits z).length = width z) :
    FPPred fun z => ReverseRecordShape
      (⟨padding z, hpaddingLength z⟩ : List.Vector Bool (width z))
      ⟨state z, hstateLength z⟩ (bits z) (decodeReverseRecord (width z) (code z)) := by
  have hstop := decodeStop_unary hwidth hcode
  have hstopBound := FPPred.lt hstop hwidth
  have hfirst := LinearProgramming.FPPred.eqString
    (reverseStateBits_mem_FP hwidth hpadding hcode (UnaryFn.const 0)) hstate
  have hwidthCtx := hwidth.comp pairFst_mem_FP
  have hpaddingCtx := mem_FP_comp pairFst_mem_FP hpadding
  have hcodeCtx := mem_FP_comp pairFst_mem_FP hcode
  have hindex := UnaryFn.length pairSnd_mem_FP
  have hafter := FPPred.lt (hstop.comp pairFst_mem_FP) hindex
  have hsame := LinearProgramming.FPPred.eqString
    (reverseStateBits_mem_FP hwidthCtx hpaddingCtx hcodeCtx hindex) hpaddingCtx
  have hpad : FPPred fun z => decodeStop (width (pairFst z)) (code (pairFst z)) <
      (pairSnd z).length → reverseStateBits (width (pairFst z)) (padding (pairFst z))
        (code (pairFst z)) (pairSnd z).length = padding (pairFst z) := by
    apply (hafter.not.or hsame).of_iff
    intro z
    classical
    simp only [imp_iff_not_or, Function.comp_apply]
  have hpadded := FPPred.forall_lt (hwidth.add (UnaryFn.const 1)) hpad
  apply (hstopBound.and (hfirst.and hpadded)).of_iff
  intro z
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  exact (reverseRecordShape_bits_iff
    (⟨padding z, hpaddingLength z⟩ : List.Vector Bool (width z))
    ⟨state z, hstateLength z⟩ ⟨bits z, hbitsLength z⟩ (code z)).symm

end RangeAvoidance
