import SchubertSandwich.Encodings.Parse
import SchubertSandwich.Encodings.Instances
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import SchubertSandwich.LinearProgramming.Words.Add

/-!
# Binary word operations

The operations compute binary sizes and complement bitstrings in polynomial time.
-/

namespace Encodings

open Complexity
open LinearProgramming

noncomputable section

/-! ### Encodings of pairs, booleans and integers -/

/-- An encoded pair brackets the concatenated encodings of its components. -/
theorem bitstringEncode_prod {α β : Type} [DataEncode α] [DataEncode β] (x : α) (y : β) :
    DataEncode.bitstringEncode (x, y) =
      false :: (DataEncode.bitstringEncode x ++ DataEncode.bitstringEncode y ++ [true]) := by
  rw [DataEncode.bitstringEncode_def, DataEncode_pair, Data.toBits_l]
  simp [DataEncode.bitstringEncode_def]

/-- An integer is written as its sign and the binary digits of its absolute value. -/
theorem bitstringEncode_int (v : ℤ) :
    DataEncode.bitstringEncode v =
      false :: (DataEncode.bitstringEncode (decide (v < 0)) ++
        DataEncode.bitstringEncode v.natAbs ++ [true]) :=
  bitstringEncode_prod (decide (v < 0)) v.natAbs


/-! ### Integers of polynomial size -/


namespace IntFn

variable {v w : List Bool → ℤ}


end IntFn

/-! ### Binary numbers -/


/-- The significant binary length is one beyond the largest index of a true digit. -/
theorem size_binValLE_eq_card (r : List Bool) :
    Nat.size (binValLE r) = ((Finset.range r.length).filter fun j => 2 ^ j ≤ binValLE r).card := by
  have hsize : Nat.size (binValLE r) ≤ r.length := Nat.size_le.mpr (binValLE_lt r)
  have h : (Finset.range r.length).filter (fun j => 2 ^ j ≤ binValLE r) =
      Finset.range (Nat.size (binValLE r)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, ← Nat.lt_size]
    omega
  rw [h, Finset.card_range]

/-- The binary numeral `2^j` of width `W` (zero if `j ≥ W`). -/
def pow2Str (W j : ℕ) : List Bool := (List.range W).map fun t => decide (t = j)

/-- A string containing one designated power-of-two bit has its prescribed width. -/
@[simp] theorem length_pow2Str (W j : ℕ) : (pow2Str W j).length = W := by
  simp [pow2Str]

/-- The binary value of a power-of-two string is the designated power of two. -/
theorem binValLE_pow2Str {W j : ℕ} (hj : j < W) : binValLE (pow2Str W j) = 2 ^ j := by
  have h : pow2Str W j =
      (List.range W).map fun t => (List.replicate j false ++ [true]).getD t false := by
    simp only [pow2Str]
    congr 1
    funext t
    rcases lt_trichotomy t j with h | rfl | h
    · rw [List.getD_append _ _ _ _ (by simpa using h)]
      simp [List.getD_eq_getElem?_getD, h, h.ne]
    · rw [List.getD_append_right _ _ _ _ (by simp)]
      simp
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      simp only [decide_eq_false_iff_not]
      omega
  rw [h, binValLE_map_range_getD _ _ (by simp; omega), binValLE_replicate_false_append]
  simp [binValLE]

/-- A fixed-width power-of-two string can be written in polynomial time. -/
theorem pow2Str_mem_FP {W J : List Bool → ℕ} (hW : UnaryFn W) (hJ : UnaryFn J) :
    (fun z => pow2Str (W z) (J z)) ∈ FP :=
  bitwise_mem_FP (len := W) (b := fun x t => decide (t = J x)) (UnaryFn.mem_FP hW)
    (FPPred.flag_mem_FP (FPPred.eq UnaryFn.index hJ.lift)) fun x i => by
      simp [pairFst_pair, pairSnd_pair]

/-- The significant bit length of a polynomial-time binary numeral is polynomial-time in unary. -/
theorem binSize_unary {R : List Bool → List Bool} (hR : R ∈ FP) :
    UnaryFn fun z => Nat.size (binValLE (R z)) := by
  have hRf : (fun w => R (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hR
  have hP : (fun w => pow2Str (R (pairFst w)).length (pairSnd w).length) ∈ FP :=
    pow2Str_mem_FP (UnaryFn.length hRf) UnaryFn.index
  have hp : FPPred fun w =>
      ¬ binValLE (R (pairFst w)) < binValLE (pow2Str (R (pairFst w)).length (pairSnd w).length) :=
    FPPred.not (fpred_binValLE_lt hRf hP fun w => by simp)
  refine ((UnaryFn.length hR).count hp).of_eq fun z => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  rw [size_binValLE_eq_card]
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [binValLE_pow2Str hj, not_lt]


end


end Encodings
