import SchubertSandwich.Encodings.IntEncode
import SchubertSandwich.LinearProgramming.Input.Parse
import SchubertSandwich.LinearProgramming.Vectors.Blocks

/-!
# Bounded binary queries of encoded integer lists

The existing signed integer encoding is read directly into larger arithmetic words. Magnitude
queries are truncated at a declared binary budget and missing list entries are zero.
-/

noncomputable section

namespace Encodings

open Complexity LinearProgramming

/-- Read the existing integer sign and its first `L` magnitude bits. -/
def boundedIntegerValue (L : ℕ) (s : List Bool) : ℤ :=
  if LinearProgramming.flagOf (LinearProgramming.childStr 0 s) then
    -(binValLE (LinearProgramming.numBits L (LinearProgramming.childStr 1 s)) : ℤ)
  else (binValLE (LinearProgramming.numBits L (LinearProgramming.childStr 1 s)) : ℤ)

/-- Read one integer-list entry with the same total binary magnitude budget. -/
def boundedIntegerListEntry (L i : ℕ) (s : List Bool) : ℤ :=
  boundedIntegerValue L (LinearProgramming.childStr i s)

/-- Every total integer query has the declared strict binary magnitude bound. -/
theorem boundedIntegerValue_abs_lt (L : ℕ) (s : List Bool) :
    |boundedIntegerValue L s| < (2 : ℤ) ^ L := by
  have h : (binValLE (LinearProgramming.numBits L (LinearProgramming.childStr 1 s)) : ℤ) <
      (2 : ℤ) ^ L := by
    exact_mod_cast (show binValLE (LinearProgramming.numBits L
      (LinearProgramming.childStr 1 s)) < 2 ^ L from by
      simpa only [LinearProgramming.length_numBits] using
        binValLE_lt (LinearProgramming.numBits L (LinearProgramming.childStr 1 s)))
  unfold boundedIntegerValue
  split_ifs <;> simpa only [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] using h

/-- Every bounded integer query fits a larger signed arithmetic word. -/
theorem boundedIntegerValue_fits (L W : ℕ) (s : List Bool) (hW : L + 2 ≤ W) :
    Fits W (boundedIntegerValue L s) :=
  fits_of_abs_le_two_pow (boundedIntegerValue_abs_lt L s).le hW

/-- Missing integer data has value zero. -/
@[simp] theorem boundedIntegerValue_nil (L : ℕ) : boundedIntegerValue L [] = 0 := by
  simp [boundedIntegerValue, LinearProgramming.childStr_nil, flagOf_nil, numBits_nil,
    binValLE_toBitsLE]

/-- Reading a fitting integer returns the original signed value. -/
theorem boundedIntegerValue_intData {L : ℕ} {v : ℤ} (hv : v.natAbs < 2 ^ L) :
    boundedIntegerValue L (intData v).toBits = v := by
  unfold boundedIntegerValue
  rw [intData, LinearProgramming.childStr_toBits, LinearProgramming.childStr_toBits]
  simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some,
    List.getElem?_cons_succ, flagOf_toBits]
  rw [LinearProgramming.numBits_toBits hv, binValLE_toBitsLE, Nat.mod_eq_of_lt hv]
  by_cases h : v < 0
  · rw [decide_eq_true h]
    change -(v.natAbs : ℤ) = v
    omega
  · rw [decide_eq_false h]
    change (v.natAbs : ℤ) = v
    omega

/-- The canonical existing integer encoding is read without conversion or a second format. -/
theorem boundedIntegerValue_encode {L : ℕ} {v : ℤ} (hv : v.natAbs < 2 ^ L) :
    boundedIntegerValue L (DataEncode.bitstringEncode v) = v :=
  boundedIntegerValue_intData hv

/-- Integer-list queries recover entries and the canonical zero padding. -/
theorem boundedIntegerListEntry_encode (L : ℕ) (values : List ℤ)
    (hvalues : ∀ v ∈ values, v.natAbs < 2 ^ L) (i : ℕ) :
    boundedIntegerListEntry L i (DataEncode.bitstringEncode values) = values.getD i 0 := by
  unfold boundedIntegerListEntry
  rw [show DataEncode.bitstringEncode values =
      (Data.l (values.map DataEncode.encode)).toBits from rfl,
    LinearProgramming.childStr_toBits, List.getElem?_map, Option.map_map,
    List.getD_eq_getElem?_getD]
  cases h : values[i]? with
  | none => simp only [Option.map_none, Option.getD_none, boundedIntegerValue_nil]
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    exact boundedIntegerValue_encode (hvalues v (List.mem_of_getElem? h))

/-- The signed integer encoding length bounds its binary magnitude. -/
theorem natAbs_lt_two_pow_integer_length (v : ℤ) :
    v.natAbs < 2 ^ (DataEncode.bitstringEncode v).length := by
  have hsize := size_mul_two_le v.natAbs
  have h : v.natAbs.size ≤ (DataEncode.bitstringEncode v).length := by
    rw [bitstringEncode_int]
    simp only [List.length_cons, List.length_append]
    omega
  exact (Nat.lt_size_self v.natAbs).trans_le (Nat.pow_le_pow_right (by norm_num) h)

/-- One total encoded-list length bounds the magnitude of each of its signed entries. -/
theorem natAbs_lt_two_pow_integer_list_length (values : List ℤ) (v : ℤ) (hv : v ∈ values) :
    v.natAbs < 2 ^ (DataEncode.bitstringEncode values).length := by
  have hentry : (DataEncode.bitstringEncode v).length ≤
      (values.map fun x => (DataEncode.bitstringEncode x).length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hv)
  have hlength := length_bitstringEncode_list values
  exact (natAbs_lt_two_pow_integer_length v).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- A signed integer of at most `L` magnitude bits uses at most `4L+8` encoded bits. -/
theorem length_integer_encode_le (L : ℕ) (v : ℤ) (hv : v.natAbs < 2 ^ L) :
    (DataEncode.bitstringEncode v).length ≤ 4 * L + 8 := by
  have hn := length_le_size_mul_four v.natAbs
  have hsize := Nat.size_le.mpr hv
  have hsign : (DataEncode.bitstringEncode (decide (v < 0))).length ≤ 4 := by
    rw [length_bitstringEncode_bool]
    split_ifs <;> omega
  rw [bitstringEncode_int]
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

/-- The ordinary signed integer-list encoding is linear in the total coordinate bit budget. -/
theorem length_integer_list_encode_le (L : ℕ) (values : List ℤ)
    (hvalues : ∀ v ∈ values, v.natAbs < 2 ^ L) :
    (DataEncode.bitstringEncode values).length ≤ values.length * (4 * L + 8) + 2 :=
  length_bitstringEncode_list_le values _ (fun v hv => length_integer_encode_le L v (hvalues v hv))

/-- A finite signed coordinate vector has an explicit polynomial input encoding length. -/
theorem length_integer_ofFn_encode_le {d : ℕ} (L : ℕ) (p : Fin d → ℤ)
    (hp : ∀ i, (p i).natAbs < 2 ^ L) :
    (DataEncode.bitstringEncode (List.ofFn p)).length ≤ d * (4 * L + 8) + 2 := by
  apply (length_integer_list_encode_le L (List.ofFn p) ?_).trans_eq
    (by rw [List.length_ofFn])
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
  exact hp i

/-- Bounded integer readers produce signed words in polynomial time at any larger width. -/
theorem boundedIntegerValue_wordFn {L W : List Bool → ℕ} {S : List Bool → List Bool}
    (hL : UnaryFn L) (hW : UnaryFn W) (hS : S ∈ FP) (hwidth : ∀ z, L z ≤ W z) :
    WordFn W fun z => boundedIntegerValue (L z) (S z) := by
  have hbits := LinearProgramming.numBits_mem_FP hL
    (LinearProgramming.childStr_mem_FP (UnaryFn.const 1) hS)
  have hmag : WordFn W fun z =>
      (binValLE (LinearProgramming.numBits (L z) (LinearProgramming.childStr 1 (S z))) : ℤ) := by
    apply mem_FP_of_eq (fitTo_mem_FP hW hbits)
    intro z
    exact fitTo_unsigned_word _ _ (by rw [LinearProgramming.length_numBits]; exact hwidth z)
  exact WordFn.ite (FPPred.of_flag
    (flagOf_mem_FP (LinearProgramming.childStr_mem_FP (UnaryFn.const 0) hS)))
    hmag.neg hmag

/-- Uniform bounded queries of encoded integer lists are polynomial-time binary words. -/
theorem boundedIntegerListEntry_wordFn {L W I : List Bool → ℕ}
    {S : List Bool → List Bool} (hL : UnaryFn L) (hW : UnaryFn W) (hI : UnaryFn I)
    (hS : S ∈ FP) (hwidth : ∀ z, L z ≤ W z) :
    WordFn W fun z => boundedIntegerListEntry (L z) (I z) (S z) :=
  boundedIntegerValue_wordFn hL hW (LinearProgramming.childStr_mem_FP hI hS) hwidth

end Encodings
