import SchubertSandwich.StrongHardness.HardnessHypothesis

/-! # Binary counter for a linear-time unary printer

Incrementing a little-endian counter changes its initial run of ones to
zeroes and sets the next bit. The number of ones pays for the carry and
the return of the tape head to the first bit.
-/

namespace StrongHardness

open Complexity

/-- The carry cost of adding one to a little-endian word. -/
def counterCarry : List Bool → ℕ
  | true :: tail => counterCarry tail + 1
  | _ => 0

/-- Increment a little-endian word without adding surplus high zeroes. -/
def counterIncrement : List Bool → List Bool
  | [] => [true]
  | false :: tail => true :: tail
  | true :: tail => false :: counterIncrement tail

/-- Increment gives the canonical binary word of the next integer. -/
theorem counterIncrement_bits (n : ℕ) : counterIncrement n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => simp [counterIncrement]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases b
    · rw [Nat.bit_false, Nat.bit1_bits]
      rfl
    · have ht : Nat.bit true n + 1 = 2 * (n + 1) := by
        rw [Nat.bit_true]
        change 2 * n + 1 + 1 = 2 * (n + 1)
        omega
      rw [ht, Nat.bit0_bits _ (by omega), counterIncrement, ih]

/-- Every carried one is removed, and the terminal write adds one. -/
theorem counterCarry_add_count (bits : List Bool) :
    counterCarry bits + (counterIncrement bits).count true = bits.count true + 1 := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
    cases b
    · simp [counterCarry, counterIncrement]
    · simp [counterCarry, counterIncrement]
      omega

/-- An initialized binary tape with its head at a specified cell. -/
def counterTape (bits : List Bool) (head : ℕ) : Tape :=
  { Tape.init (bits.map Γ.ofBool) with head := head }

/-- At the boundary of a prefix, the next symbol is the first bit or blank. -/
theorem counterTape_read_prefix (prior rest : List Bool) :
    (counterTape (prior ++ rest) (prior.length + 1)).read =
      (rest.head?.map Γ.ofBool).getD Γ.blank := by
  change (Tape.init ((prior ++ rest).map Γ.ofBool)).cells (prior.length + 1) = _
  rw [Tape.init_cells_succ, List.map_append, List.getElem?_append_right (by simp)]
  cases rest <;> simp

/-- Writing at the boundary of a prefix replaces or adds the next bit. -/
theorem counterTape_write_prefix (prior rest : List Bool) (bit : Bool) :
    (counterTape (prior ++ rest) (prior.length + 1)).write (Γ.ofBool bit) =
      counterTape (prior ++ bit :: rest.tail) (prior.length + 1) := by
  apply Tape.ext
  · exact Tape.write_head _ _
  · funext cell
    unfold Tape.write
    have hp : (counterTape (prior ++ rest) (prior.length + 1)).head ≠ 0 :=
      Nat.succ_ne_zero _
    rw [ite_eq_right hp]
    change Function.update (Tape.init ((prior ++ rest).map Γ.ofBool)).cells
      (prior.length + 1) (Γ.ofBool bit) cell =
      (Tape.init ((prior ++ bit :: rest.tail).map Γ.ofBool)).cells cell
    cases cell with
    | zero => rw [Function.update_of_ne (by omega), Tape.init_cells_zero, Tape.init_cells_zero]
    | succ i =>
      rcases lt_trichotomy i prior.length with hi | hi | hi
      · rw [Function.update_of_ne (by omega), Tape.init_cells_succ, Tape.init_cells_succ,
          List.map_append, List.map_append,
          List.getElem?_append_left (by simpa using hi),
          List.getElem?_append_left (by simpa using hi)]
      · subst i
        rw [Function.update_self, Tape.init_cells_succ, List.map_append,
          List.getElem?_append_right (by simp)]
        simp
      · rw [Function.update_of_ne (by omega), Tape.init_cells_succ, Tape.init_cells_succ,
          List.map_append, List.map_append,
          List.getElem?_append_right (by simp; omega),
          List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map]
        obtain ⟨j, hj⟩ : ∃ j, i - prior.length = j + 1 := ⟨i - prior.length - 1, by omega⟩
        rw [hj]
        cases rest <;> simp

end StrongHardness
