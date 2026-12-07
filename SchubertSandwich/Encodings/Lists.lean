import SchubertSandwich.Encodings.Encoding
import Complexitylib.Classes.P
import Complexitylib.Classes.PCP.Internal.DataScan
import Complexitylib.Classes.Containments.Internal.BinArith

/-!
# Reading binary list encodings

Polynomial-time operations read the children and binary digits of serialized data trees.
-/

namespace Encodings

open Complexity

noncomputable section


/-! ### Encoded lists -/

/-- An encoded list without its outer brackets. -/
def innerStr (s : List Bool) : List Bool := (s.drop 1).take (s.length - 2)

/-- Removing the two enclosing brackets is polynomial-time. -/
theorem innerStr_mem_FP {S : List Bool → List Bool} (hS : S ∈ FP) :
    (fun z => innerStr (S z)) ∈ FP :=
  take_mem_FP (drop_mem_FP hS (UnaryFn.const 1))
    (UnaryFn.sub (UnaryFn.length hS) (UnaryFn.const 2))

/-- The encoding of the `i`-th entry of an encoded list; empty past its end. -/
def childStr (i : ℕ) (s : List Bool) : List Bool :=
  DataScan.childOf DataScan.scanPoly (DataScan.scanArg i (innerStr s))

/-- An indexed child of an encoded list is accessible in polynomial time. -/
theorem childStr_mem_FP {I : List Bool → ℕ} {S : List Bool → List Bool} (hI : UnaryFn I)
    (hS : S ∈ FP) : (fun z => childStr (I z) (S z)) ∈ FP := by
  have h := DataScan.scanArg_mem_FP (UnaryFn.mem_FP hI) (innerStr_mem_FP hS)
  refine mem_FP_of_eq (mem_FP_comp h (DataScan.childOf_mem_FP DataScan.scanPoly)) fun z => ?_
  simp only [Function.comp_apply, List.length_replicate, childStr]

/-- Reading a child of a serialized data list returns its serialized entry. -/
theorem childStr_toBits (i : ℕ) (xs : List Data) :
    childStr i (Data.l xs).toBits = ((xs[i]?).map Data.toBits).getD [] := by
  rw [childStr, innerStr, DataScan.inner_toBits, DataScan.child_flatten]

/-- An empty bitstring has no encoded children. -/
theorem childStr_nil (i : ℕ) : childStr i [] = [] := by
  have h := DataScan.child_flatten i []
  simp only [List.map_nil, List.flatten_nil, List.getElem?_nil, Option.map_none,
    Option.getD_none] at h
  simpa [childStr, innerStr] using h

/-- The number of entries of an encoded list. -/
def childNum (s : List Bool) : ℕ :=
  (DataScan.childCount DataScan.scanPoly (DataScan.scanArg 0 (innerStr s))).length

/-- The number of children in an encoded list is polynomial-time in unary. -/
theorem childNum_unary {S : List Bool → List Bool} (hS : S ∈ FP) :
    UnaryFn fun z => childNum (S z) := by
  have h := DataScan.scanArg_mem_FP (UnaryFn.mem_FP (UnaryFn.const 0)) (innerStr_mem_FP hS)
  refine UnaryFn.of_eq (UnaryFn.length (mem_FP_comp h
    (DataScan.childCount_mem_FP DataScan.scanPoly))) fun z => ?_
  simp only [Function.comp_apply, List.length_replicate, childNum]

/-- Counting children of a serialized data list gives the list length. -/
theorem childNum_toBits (xs : List Data) : childNum (Data.l xs).toBits = xs.length := by
  rw [childNum, innerStr, DataScan.inner_toBits, DataScan.childCount_flatten,
    List.length_replicate]

/-- An encoded list child is its entry encoding, or empty past the end. -/
theorem childStr_bitstringEncode {α : Type} [DataEncode α] (L : List α) (i : ℕ) :
    childStr i (DataEncode.bitstringEncode L) =
      ((L[i]?).map DataEncode.bitstringEncode).getD [] := by
  rw [show DataEncode.bitstringEncode L = (Data.l (L.map DataEncode.encode)).toBits from rfl,
    childStr_toBits, List.getElem?_map, Option.map_map]
  rfl

/-- Counting entries in an encoded list gives its length. -/
theorem childNum_bitstringEncode {α : Type} [DataEncode α] (L : List α) :
    childNum (DataEncode.bitstringEncode L) = L.length := by
  rw [show DataEncode.bitstringEncode L = (Data.l (L.map DataEncode.encode)).toBits from rfl,
    childNum_toBits, List.length_map]

/-! ### Encoded natural numbers -/

/-- Binary digit `j` of an encoded natural number: its `j`-th child encodes a one with four
symbols and a zero with two. -/
def bitAt (j : ℕ) (s : List Bool) : Bool := decide (2 < (childStr j s).length)

/-- The `W` lowest binary digits, least significant first, of an encoded natural number. -/
def numBits (W : ℕ) (s : List Bool) : List Bool := (List.range W).map fun j => bitAt j s


/-- Reading a polynomially bounded number of binary digits is polynomial-time. -/
theorem numBits_mem_FP {W : List Bool → ℕ} {S : List Bool → List Bool} (hW : UnaryFn W)
    (hS : S ∈ FP) : (fun z => numBits (W z) (S z)) ∈ FP := by
  have hp : FPPred fun w => 2 < (childStr (pairSnd w).length (S (pairFst w))).length :=
    FPPred.lt (UnaryFn.const 2)
      (UnaryFn.length (childStr_mem_FP UnaryFn.index (mem_FP_comp pairFst_mem_FP hS)))
  exact bitwise_mem_FP (len := W) (b := fun x j => bitAt j (S x)) (UnaryFn.mem_FP hW)
    (FPPred.flag_mem_FP hp) fun x i => by simp [bitAt]

/-- Reading a digit from an encoded natural number returns its binary digit. -/
theorem bitAt_bitstringEncode (x j : ℕ) :
    bitAt j (DataEncode.bitstringEncode x) = x.bits.getD j false := by
  rw [show DataEncode.bitstringEncode x = DataEncode.bitstringEncode x.bits from rfl, bitAt,
    childStr_bitstringEncode, List.getD_eq_getElem?_getD]
  cases x.bits[j]? with
  | none => rfl
  | some b => cases b <;> simp [length_bitstringEncode_bool]

/-- An absent encoded natural number has every digit read as false. -/
theorem bitAt_nil (j : ℕ) : bitAt j [] = false := by
  simp [bitAt, childStr_nil]

/-- Padding a binary word with high zero digits preserves its value. -/
theorem binValLE_map_range_getD :
    ∀ (l : List Bool) (W : ℕ), l.length ≤ W →
      binValLE ((List.range W).map fun j => l.getD j false) = binValLE l
  | [], W, _ => by
    have : ((List.range W).map fun j => ([] : List Bool).getD j false) =
        List.replicate W false := by
      apply List.ext_getElem <;> simp
    rw [this, binValLE_replicate_false]
    rfl
  | b :: l, W, h => by
    obtain ⟨W, rfl⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by simp at h; omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, binValLE_cons, binValLE_cons]
    have ih := binValLE_map_range_getD l W (by simp at h; omega)
    have hf : ((fun j => (b :: l).getD j false) ∘ Nat.succ) = fun j => l.getD j false := by
      funext j
      simp
    rw [hf, ih]
    simp

/-- Reading all significant digits recovers the encoded natural number. -/
theorem binValLE_numBits_bitstringEncode {W x : ℕ} (hx : x.size ≤ W) :
    binValLE (numBits W (DataEncode.bitstringEncode x)) = x := by
  have h : numBits W (DataEncode.bitstringEncode x) =
      (List.range W).map fun j => x.bits.getD j false := by
    simp only [numBits, bitAt_bitstringEncode]
  rw [h, binValLE_map_range_getD _ _ (by rw [Nat.size_eq_bits_len]; exact hx), binValLE_bits]

/-- Reading digits from an empty encoding gives zero. -/
theorem binValLE_numBits_nil (W : ℕ) : binValLE (numBits W []) = 0 := by
  have : numBits W [] = List.replicate W false := by
    apply List.ext_getElem <;> simp [numBits, bitAt_nil]
  rw [this, binValLE_replicate_false]

/-- The value of an entry of an encoded list of numbers. -/
theorem binValLE_numBits_childStr {W : ℕ} (L : List ℕ) (i : ℕ) (hL : ∀ x ∈ L, x.size ≤ W) :
    binValLE (numBits W (childStr i (DataEncode.bitstringEncode L))) = L.getD i 0 := by
  rw [childStr_bitstringEncode, List.getD_eq_getElem?_getD]
  cases h : L[i]? with
  | none => exact binValLE_numBits_nil W
  | some x =>
    exact binValLE_numBits_bitstringEncode (hL x (List.mem_of_getElem? h))

end

end Encodings
