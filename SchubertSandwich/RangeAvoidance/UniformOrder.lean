import SchubertSandwich.RangeAvoidance.TreeWordOrder
import SchubertSandwich.Encodings.IntEncode

/-!
# Uniform comparison of fixed-width words

Two equal-length Boolean words are compared by their first differing bit. A bounded search for that
position uses only prefix equality and bit reads, giving a polynomial-time lexicographic comparison.
-/

namespace RangeAvoidance

open Complexity

/-- Lexicographic comparison of equal-length polynomial-time bitstrings is polynomial-time. -/
theorem sameLength_lex_fpPred {left right : List Bool → List Bool}
    (hleft : left ∈ FP) (hright : right ∈ FP)
    (hlength : ∀ code, (left code).length = (right code).length) :
    FPPred fun code => left code < right code := by
  have hleftCtx := mem_FP_comp pairFst_mem_FP hleft
  have hrightCtx := mem_FP_comp pairFst_mem_FP hright
  have hindex := UnaryFn.length pairSnd_mem_FP
  have hprefix := LinearProgramming.FPPred.eqString
    (take_mem_FP hleftCtx hindex) (take_mem_FP hrightCtx hindex)
  have hfalse : FPPred fun code =>
      ((left (pairFst code))[(pairSnd code).length]?).getD false = false :=
    (FPPred.getBit hleftCtx hindex).not.of_iff (fun code => by
      cases hbit : ((left (pairFst code))[(pairSnd code).length]?).getD false <;>
        simp [Function.comp_apply, hbit])
  have htrue := FPPred.getBit hrightCtx hindex
  have hsearch := FPPred.exists_lt (UnaryFn.length hleft) (hprefix.and (hfalse.and htrue))
  apply hsearch.of_iff
  intro code
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
  have h := word_lt_iff_first_difference
    (⟨left code, rfl⟩ : List.Vector Bool (left code).length)
    (⟨right code, (hlength code).symm⟩ : List.Vector Bool (left code).length)
  change (left code < right code) ↔ _ at h
  simpa only [List.getD_eq_getElem?_getD] using h.symm

end RangeAvoidance
