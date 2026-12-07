import SchubertSandwich.Encodings.NaturalBinaryOutput
import SchubertSandwich.Encodings.Encoding

/-! # Polynomial-time serialization of grid numerators

A grid witness stores fixed-width unsigned fields. The evaluator uses
ordinary serialized integers, so each field is canonically serialized
without converting its binary magnitude to unary.
-/

namespace ConditionalCounting

open Complexity Encodings LinearProgramming

/-- A polynomial-time bit string can be serialized as a list of booleans. -/
theorem boolListEncode_mem_FP {B : List Bool → List Bool} (hB : B ∈ FP) :
    (fun z => DataEncode.bitstringEncode (B z)) ∈ FP := by
  let e (z : List Bool) (i : ℕ) :=
    DataEncode.bitstringEncode ((B z).getD i false)
  have htest : FPPred fun y => (B (pairFst y)).getD (pairSnd y).length false = true := by
    exact FPPred.getBit (mem_FP_comp pairFst_mem_FP hB) UnaryFn.index
  have he : (fun y => e (pairFst y) (pairSnd y).length) ∈ FP := by
    refine mem_FP_of_eq (FPPred.ite_mem_FP htest (constFn_mem_FP (DataEncode.bitstringEncode true))
      (constFn_mem_FP (DataEncode.bitstringEncode false))) fun y => ?_
    unfold e
    cases (B (pairFst y)).getD (pairSnd y).length false <;> simp
  have hf := flatMap_range_mem_FP' (UnaryFn.length hB) he
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP [false])
    (Cobham.appendFn_mem_FP hf (constFn_mem_FP [true]))) fun z => ?_
  rw [DataEncode.bitstringEncode_list]
  simp only [List.singleton_append, List.flatMap]
  have h : (List.range (B z).length).map (fun i => (B z).getD i false) = B z := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h₂]
  change false :: (((List.range (B z).length).map
      (fun i => DataEncode.bitstringEncode ((B z).getD i false))).flatten ++ [true]) = _
  have hh := congrArg (List.map (DataEncode.bitstringEncode (α := Bool))) h
  rw [List.map_map] at hh
  exact congrArg (fun l : List (List Bool) => false :: (l.flatten ++ [true])) hh

/-- A nonnegative integer in a fitting signed word has a polynomial-time canonical serialization. -/
theorem nonnegativeIntEncode_mem_FP {W : List Bool → ℕ} {v : List Bool → ℤ}
    (hv : WordFn W v) (hfits : ∀ z, Fits (W z) (v z)) (hn : ∀ z, 0 ≤ v z) :
    (fun z => DataEncode.bitstringEncode (v z)) ∈ FP := by
  have hbits := wordFn_toNat_bits_mem_FP hv hfits
  have hcode := boolListEncode_mem_FP hbits
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP
    (constFn_mem_FP (false :: DataEncode.bitstringEncode false))
    (Cobham.appendFn_mem_FP hcode (constFn_mem_FP [true]))) fun z => ?_
  have hEq : (v z).toNat = (v z).natAbs := by
    have hz := hn z
    cases he : v z with
    | ofNat _ => rfl
    | negSucc _ => omega
  rw [bitstringEncode_int, decide_eq_false (not_lt.mpr (hn z))]
  simp only [List.cons_append, List.append_assoc, hEq]
  rfl

/-- The standard finite coordinate list can be written in polynomial time from its unsigned
words. -/
theorem nonnegativeIntVectorEncode_mem_FP {D W : List Bool → ℕ} {v : List Bool → ℕ → ℤ}
    (hD : UnaryFn D)
    (hv : WordFn (fun y => W (pairFst y)) fun y => v (pairFst y) (pairSnd y).length)
    (hfits : ∀ z i, Fits (W z) (v z i)) (hn : ∀ z i, 0 ≤ v z i) :
    (fun z => DataEncode.bitstringEncode (List.ofFn (fun i : Fin (D z) => v z i.val))) ∈ FP := by
  have he := nonnegativeIntEncode_mem_FP hv (fun y => hfits _ _) (fun y => hn _ _)
  have hf := flatMap_range_mem_FP' hD (e := fun z i => DataEncode.bitstringEncode (v z i)) he
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP [false])
    (Cobham.appendFn_mem_FP hf (constFn_mem_FP [true]))) fun z => ?_
  rw [DataEncode.bitstringEncode_list, List.map_ofFn]
  have hl : (List.range (D z)).map (fun i => DataEncode.bitstringEncode (v z i)) =
      List.ofFn (fun i : Fin (D z) => DataEncode.bitstringEncode (v z i.val)) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  change false :: (((List.range (D z)).map (fun i =>
    DataEncode.bitstringEncode (v z i))).flatten ++ [true]) = _
  rw [hl]
  rfl

end ConditionalCounting
