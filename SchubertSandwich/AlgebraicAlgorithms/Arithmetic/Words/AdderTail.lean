import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.Packing
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.LayerTail

/-! # Boolean output layers for fixed-width addition -/

namespace RelativizedClasses

open Complexity

/-- Three layers implement exclusive or in the fourth and fifth register banks. -/
def wordXorGate (n : ℕ) (left right : ℕ → ℕ) (phase wire : ℕ) : AddressedGate :=
  let bank := wire / carryBankSize n
  let i := wire % carryBankSize n % n
  match phase with
  | 0 =>
    if bank = 4 then .disj (left i) (right i)
    else if bank = 5 then .conj (left i) (right i)
    else .copy wire
  | 1 => if bank = 5 then .neg wire else .copy wire
  | 2 => if bank = 4 then .conj wire (carryWire n 5 0 i) else .copy wire
  | _ => .copy wire

/-- Apply exclusive or to the operands and then to the carry, before projecting the output. -/
def carrySumGate (n phase wire : ℕ) : AddressedGate :=
  if phase < 3 then wordXorGate n id (n + ·) phase wire
  else if phase < 6 then
    wordXorGate n (carryWire n 4 0) (fun i => carryWire n 1 i 0) (phase - 3) wire
  else if wire < n then .copy (carryWire n 4 0 wire) else .copy wire

/-- A fixed-width adder with two input words and one output word. -/
abbrev carryAdderSchedule (q : ℕ) : LayerSchedule :=
  (carryReductionSchedule q).append 7 (2 ^ q)
    ((by omega : 2 ^ q ≤ 2 * 2 ^ q).trans (carry_inputs_le_width (Nat.pow_pos (by decide))))
    (carrySumGate (2 ^ q))

private theorem xor_gate_value (a b : Bool) : ((a || b) && Bool.not (a && b)) = xor a b := by
  cases a <;> cases b <;> rfl

/-- Embed three xor layers into any tail with the required register banks. -/
theorem wordXor_tail_contents {s : LayerSchedule} {n steps results start : ℕ}
    (hwidth : carryWidth n ≤ s.width) (hresults : results ≤ s.width)
    (tail : ℕ → ℕ → AddressedGate) (input : Fin s.literalCount → Bool)
    (left right : ℕ → ℕ) (i : Fin n) (hsteps : start + 3 ≤ steps)
    (hgate : ∀ phase < 3, ∀ w, tail (start + phase) w = wordXorGate n left right phase w) :
    let contents := (s.append steps results hresults tail).contents input
    contents (s.depth + start + 3) (carryWire n 4 0 i.val) =
      xor (contents (s.depth + start) (left i.val)) (contents (s.depth + start) (right i.val)) := by
  let contents := (s.append steps results hresults tail).contents input
  have hstep (phase : ℕ) (hp : phase < 3) (bank : ℕ) (hb : bank < 7) :
      contents (s.depth + start + (phase + 1)) (carryWire n bank 0 i.val) =
        (wordXorGate n left right phase (carryWire n bank 0 i.val)).eval
          (contents (s.depth + start + phase)) := by
    have hw : carryWire n bank 0 i.val < s.width :=
      (carryWire_lt_width hb (by have := i.isLt; omega) i.isLt).trans_le hwidth
    have he := s.contents_append_next steps results hresults tail input
      (step := start + phase) (by omega : start + phase < steps) hw
    rw [hgate phase hp] at he
    simpa only [contents, Nat.add_assoc] using he
  have hrow : 0 < n + n := by have := i.isLt; omega
  change contents (s.depth + start + (2 + 1)) (carryWire n 4 0 i.val) = _
  rw [hstep 2 (by decide) 4 (by decide)]
  simp only [wordXorGate, carryWire_bank hrow i.isLt, carryWire_col hrow i.isLt,
    AddressedGate.eval, ite_true]
  rw [hstep 1 (by decide) 4 (by decide), hstep 1 (by decide) 5 (by decide)]
  simp only [wordXorGate, carryWire_bank hrow i.isLt, AddressedGate.eval,
    Nat.reduceEqDiff, ite_true, ite_false]
  rw [hstep 0 (by decide) 4 (by decide), hstep 0 (by decide) 5 (by decide)]
  simp only [wordXorGate, carryWire_bank hrow i.isLt, carryWire_col hrow i.isLt,
    AddressedGate.eval, Nat.reduceEqDiff, ite_true, ite_false]
  exact xor_gate_value _ _

/-- The three-input exclusive or of the adder network is the full-adder sum bit. -/
theorem wordXor_sumBit (a b c : Bool) : xor (xor a b) c = sumB c a b := by
  cases a <;> cases b <;> cases c <;> rfl

end RelativizedClasses
