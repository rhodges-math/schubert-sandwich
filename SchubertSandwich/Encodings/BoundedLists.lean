import SchubertSandwich.Encodings.Parse
import SchubertSandwich.LinearProgramming.Vectors.Blocks
import Complexitylib.Classes.P.DataEncode
import Mathlib.Data.List.GetD

/-!
# Bounded natural-list parsing

Binary entries are capped at a unary bound before any unary computation. This keeps every
malformed or oversized numeral polynomially bounded, while valid bounded lists decode exactly.
-/

noncomputable section

namespace Encodings

open Complexity LinearProgramming

/-- Read one natural entry of an encoded triple, capped at a provided natural bound. -/
def boundedTripleEntry (cap listIndex entryIndex : ℕ) (z : List Bool) : ℕ :=
  min (binValLE (valStr listIndex entryIndex z)) cap

/-- Every decoded entry is bounded even on malformed input. -/
theorem boundedTripleEntry_le (cap listIndex entryIndex : ℕ) (z : List Bool) :
    boundedTripleEntry cap listIndex entryIndex z ≤ cap := Nat.min_le_right _ _

/-- Optionally reverse bounded values by the finite-set reversal formula. -/
def boundedVectorEntry (reverse : Bool) (cap listIndex entryIndex : ℕ) (z : List Bool) : ℕ :=
  if reverse then cap - 1 - boundedTripleEntry cap listIndex entryIndex z
  else boundedTripleEntry cap listIndex entryIndex z

/-- Ordinary and reversed parsed values obey the same total unary cap. -/
theorem boundedVectorEntry_le (reverse : Bool) (cap listIndex entryIndex : ℕ) (z : List Bool) :
    boundedVectorEntry reverse cap listIndex entryIndex z ≤ cap := by
  cases reverse
  · exact boundedTripleEntry_le _ _ _ _
  · change cap - 1 - boundedTripleEntry cap listIndex entryIndex z ≤ cap
    omega

/-- Bounded binary entry parsing is polynomial-time as a unary natural. -/
theorem boundedTripleEntry_unary {Z : List Bool → List Bool} {C B I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hC : UnaryFn C) (hB : UnaryFn B) (hI : UnaryFn I) :
    UnaryFn fun z => boundedTripleEntry (C z) (B z) (I z) (Z z) := by
  have h := UnaryFn.fromBitsLE_min (numBits_mem_FP (width_unary hZ)
    (childStr_mem_FP hI (childStr_mem_FP hB hZ))) hC
  simpa only [boundedTripleEntry, valStr, LinearProgramming.binValLE_eq_fromBitsLE] using h

/-- Reversing bounded parsed values preserves polynomial-time unary computation. -/
theorem boundedVectorEntry_unary (reverse : Bool)
    {Z : List Bool → List Bool} {C B I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hC : UnaryFn C) (hB : UnaryFn B) (hI : UnaryFn I) :
    UnaryFn fun z => boundedVectorEntry reverse (C z) (B z) (I z) (Z z) := by
  cases reverse
  · exact boundedTripleEntry_unary hZ hC hB hI
  · exact (hC.sub (UnaryFn.const 1)).sub (boundedTripleEntry_unary hZ hC hB hI)

/-- Valid triple entries are recovered up to the explicitly chosen cap. -/
theorem boundedTripleEntry_encodeTriple (cap : ℕ) (a b c : List ℕ) {ℓ : ℕ}
    (hℓ : ℓ < 3) (i : ℕ) :
    boundedTripleEntry cap ℓ i (encodeTriple a b c) = min ((listOf a b c ℓ).getD i 0) cap := by
  rw [boundedTripleEntry, binValLE_valStr a b c hℓ i]

/-- An entry within the cap is decoded exactly. -/
theorem boundedTripleEntry_eq_getD (cap : ℕ) (a b c : List ℕ) {ℓ : ℕ}
    (hℓ : ℓ < 3) (i : ℕ) (hi : (listOf a b c ℓ).getD i 0 ≤ cap) :
    boundedTripleEntry cap ℓ i (encodeTriple a b c) = (listOf a b c ℓ).getD i 0 := by
  rw [boundedTripleEntry_encodeTriple cap a b c hℓ i, min_eq_left hi]

/-- The number of children in one list of an encoded triple. -/
def tripleListLength (listIndex : ℕ) (z : List Bool) : ℕ := childNum (childStr listIndex z)

/-- Triple list lengths are polynomial-time unary values, including on malformed input. -/
theorem tripleListLength_unary {Z : List Bool → List Bool} {B : List Bool → ℕ}
    (hZ : Z ∈ FP) (hB : UnaryFn B) :
    UnaryFn fun z => tripleListLength (B z) (Z z) :=
  childNum_unary (childStr_mem_FP hB hZ)

/-- The length parser recovers each valid list of a triple. -/
theorem tripleListLength_encodeTriple (a b c : List ℕ) {ℓ : ℕ} (hℓ : ℓ < 3) :
    tripleListLength ℓ (encodeTriple a b c) = (listOf a b c ℓ).length := by
  rw [tripleListLength, childStr_encodeTriple a b c hℓ, childNum_bitstringEncode]

/-- The bounded natural list recovered from one child of an encoded triple. -/
def boundedTripleList (cap listIndex : ℕ) (z : List Bool) : List ℕ :=
  (List.range (tripleListLength listIndex z)).map fun i => boundedTripleEntry cap listIndex i z


/-- A bounded valid list is recovered exactly by the total capped parser. -/
theorem boundedTripleList_encodeTriple (cap : ℕ) (a b c : List ℕ) {ℓ : ℕ}
    (hℓ : ℓ < 3) (hbound : ∀ x ∈ listOf a b c ℓ, x ≤ cap) :
    boundedTripleList cap ℓ (encodeTriple a b c) = listOf a b c ℓ := by
  unfold boundedTripleList
  rw [tripleListLength_encodeTriple a b c hℓ]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro i _ hi
    simp only [List.getElem_map, List.getElem_range]
    have hget : (listOf a b c ℓ).getD i 0 = (listOf a b c ℓ)[i] :=
      List.getD_eq_getElem _ _ hi
    have hcap : (listOf a b c ℓ).getD i 0 ≤ cap := by
      rw [hget]
      exact hbound _ (List.getElem_mem hi)
    rw [boundedTripleEntry_eq_getD cap a b c hℓ i hcap]
    exact hget

/-- The canonical serialized form of the bounded parsed list. -/
def boundedTripleListCode (cap listIndex : ℕ) (z : List Bool) : List Bool :=
  DataEncode.bitstringEncode (boundedTripleList cap listIndex z)

/-- Writing the canonical bounded parsed list is polynomial-time. -/
theorem boundedTripleListCode_mem_FP {Z : List Bool → List Bool} {C B : List Bool → ℕ}
    (hZ : Z ∈ FP) (hC : UnaryFn C) (hB : UnaryFn B) :
    (fun z => boundedTripleListCode (C z) (B z) (Z z)) ∈ FP := by
  have hentry := natEncode_mem_FP (boundedTripleEntry_unary (mem_FP_comp pairFst_mem_FP hZ)
    (hC.comp pairFst_mem_FP) (hB.comp pairFst_mem_FP) UnaryFn.idx)
  have hbody := flatMap_range_mem_FP'
    (e := fun z i => DataEncode.bitstringEncode (boundedTripleEntry (C z) (B z) i (Z z)))
    (tripleListLength_unary hZ hB) hentry
  refine mem_FP_of_eq (mem_FP_comp
    (Cobham.appendFn_mem_FP hbody (constFn_mem_FP [true])) (Cobham.cons_mem_FP false)) ?_
  intro z
  rw [boundedTripleListCode, DataEncode.bitstringEncode_list]
  simp only [boundedTripleList, List.map_map, List.flatMap_def]
  rfl

/-- Re-encode all three parsed bounded lists in the canonical binary triple format. -/
def boundedTripleCode (cap : ℕ) (z : List Bool) : List Bool :=
  encodeTriple (boundedTripleList cap 0 z) (boundedTripleList cap 1 z) (boundedTripleList cap 2 z)

/-- Canonical re-encoding of a capped triple is polynomial-time. -/
theorem boundedTripleCode_mem_FP {Z : List Bool → List Bool} {C : List Bool → ℕ}
    (hZ : Z ∈ FP) (hC : UnaryFn C) : (fun z => boundedTripleCode (C z) (Z z)) ∈ FP := by
  have h0 := boundedTripleListCode_mem_FP hZ hC (UnaryFn.const 0)
  have h1 := boundedTripleListCode_mem_FP hZ hC (UnaryFn.const 1)
  have h2 := boundedTripleListCode_mem_FP hZ hC (UnaryFn.const 2)
  have hbody := Cobham.appendFn_mem_FP h0 (Cobham.appendFn_mem_FP h1 h2)
  refine mem_FP_of_eq (mem_FP_comp
    (Cobham.appendFn_mem_FP hbody (constFn_mem_FP [true])) (Cobham.cons_mem_FP false)) ?_
  intro z
  rw [boundedTripleCode, encodeTriple, DataEncode.bitstringEncode_list]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]
  rfl

/-- Equality with the canonical bounded re-encoding is a polynomial-time test. -/
theorem boundedTripleCanonical_fpPred {Z : List Bool → List Bool} {C : List Bool → ℕ}
    (hZ : Z ∈ FP) (hC : UnaryFn C) :
    FPPred fun z => boundedTripleCode (C z) (Z z) = Z z :=
  FPPred.eqString (boundedTripleCode_mem_FP hZ hC) hZ

/-- Canonical re-encoding preserves every valid bounded triple exactly. -/
theorem boundedTripleCode_encodeTriple (cap : ℕ) (a b c : List ℕ)
    (ha : ∀ x ∈ a, x ≤ cap) (hb : ∀ x ∈ b, x ≤ cap) (hc : ∀ x ∈ c, x ≤ cap) :
    boundedTripleCode cap (encodeTriple a b c) = encodeTriple a b c := by
  have h0 := boundedTripleList_encodeTriple cap a b c (by omega : 0 < 3)
    (by simpa [listOf] using ha)
  have h1 := boundedTripleList_encodeTriple cap a b c (by omega : 1 < 3)
    (by simpa [listOf] using hb)
  have h2 := boundedTripleList_encodeTriple cap a b c (by omega : 2 < 3)
    (by simpa [listOf] using hc)
  simp only [boundedTripleCode, h0, h1, h2, listOf, List.getD_cons_zero, List.getD_cons_succ]

end Encodings
