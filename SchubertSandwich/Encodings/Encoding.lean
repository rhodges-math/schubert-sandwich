import Complexitylib.Encoding.DataEncode
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Common

/-!
# Binary encodings of triples of natural-number lists

The encoding is the serialized list of the three lists. Its length is the total length of the
entry encodings plus the enclosing brackets.
-/

namespace Encodings

noncomputable section

/-- The bitstring encoding of an input triple `(a, b, c)`: complexitylib's canonical encoding of
the list `[a, b, c]`, natural numbers in binary. -/
def encodeTriple (a b c : List ℕ) : List Bool :=
  Complexity.DataEncode.bitstringEncode [a, b, c]


/-! ### Encoding lengths -/

open Complexity

/-- A serialized list has two brackets in addition to the encodings of its entries. -/
theorem length_bitstringEncode_list {α : Type} [DataEncode α] (l : List α) :
    (DataEncode.bitstringEncode l).length =
      ((l.map fun x => (DataEncode.bitstringEncode x).length).sum) + 2 := by
  rw [DataEncode.bitstringEncode_list]
  simp only [List.length_cons, List.length_append, List.length_flatten, List.map_map]
  rfl

/-- Uniform entry lengths give a linear bound for the existing serialized list format. -/
theorem length_bitstringEncode_list_le {α : Type} [DataEncode α] (l : List α) (C : ℕ)
    (h : ∀ x ∈ l, (DataEncode.bitstringEncode x).length ≤ C) :
    (DataEncode.bitstringEncode l).length ≤ l.length * C + 2 := by
  rw [length_bitstringEncode_list]
  suffices hs : (l.map fun x => (DataEncode.bitstringEncode x).length).sum ≤ l.length * C by
    omega
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
    omega

/-- The boolean encoding has length four for true and two for false. -/
theorem length_bitstringEncode_bool (x : Bool) :
    (DataEncode.bitstringEncode x).length = if x then 4 else 2 := by
  cases x <;> simp [DataEncode.bitstringEncode, DataEncode.encode, Data.toBits_l]

/-- The natural-number encoding serializes the boolean encodings of its binary digits. -/
theorem length_bitstringEncode_nat (x : ℕ) :
    (DataEncode.bitstringEncode x).length =
      ((x.bits.map fun b => if b then 4 else 2).sum) + 2 := by
  change (DataEncode.bitstringEncode x.bits).length = _
  rw [length_bitstringEncode_list]
  simp only [length_bitstringEncode_bool]

/-- An encoded natural number uses at least twice its binary size, plus two brackets. -/
theorem size_mul_two_le (x : ℕ) :
    2 * Nat.size x + 2 ≤ (DataEncode.bitstringEncode x).length := by
  rw [length_bitstringEncode_nat, ← Nat.size_eq_bits_len]
  suffices h : ∀ l : List Bool, 2 * l.length ≤ (l.map fun b => if b then 4 else 2).sum by
    have := h x.bits
    omega
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    split_ifs <;> omega

/-- An encoded natural number uses at most four times its binary size, plus two brackets. -/
theorem length_le_size_mul_four (x : ℕ) :
    (DataEncode.bitstringEncode x).length ≤ 4 * Nat.size x + 2 := by
  rw [length_bitstringEncode_nat, ← Nat.size_eq_bits_len]
  suffices h : ∀ l : List Bool, (l.map fun b => if b then 4 else 2).sum ≤ 4 * l.length by
    have := h x.bits
    omega
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    split_ifs <;> omega

/-- A serialized triple adds eight brackets to the encodings of all natural-number entries. -/
theorem length_encodeTriple (a b c : List ℕ) :
    (encodeTriple a b c).length =
      ((a ++ b ++ c).map fun x => (DataEncode.bitstringEncode x).length).sum + 8 := by
  rw [encodeTriple, length_bitstringEncode_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    length_bitstringEncode_list, List.map_append, List.sum_append]
  omega


end

end Encodings
