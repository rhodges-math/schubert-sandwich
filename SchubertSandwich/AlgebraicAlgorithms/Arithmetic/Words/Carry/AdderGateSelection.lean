import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.AdderDescription
import Mathlib.Tactic.IntervalCases

/-! # Selecting a carry instruction from the computed operand registers -/

namespace RelativizedClasses

open Complexity

/-- Addresses used by the adder's loading, reduction, and xor gates. -/
structure CarryWireOperands (α : Type) where
  /-- The requested wire itself. -/
  self : α
  /-- The indexed column of the left input word. -/
  left : α
  /-- The indexed column of the right input word. -/
  right : α
  /-- Generate bit of the lower carry block. -/
  lowerGenerate : α
  /-- Generate bit of the upper carry block. -/
  upperGenerate : α
  /-- Propagate bit of the lower carry block. -/
  lowerPropagate : α
  /-- Propagate bit of the upper carry block. -/
  upperPropagate : α
  /-- The and term held for the next carry transition. -/
  product : α
  /-- The complementary xor term for the column. -/
  xorMask : α
  /-- The xor value computed in the column. -/
  xorValue : α
  /-- The completed carry bit for the column. -/
  carry : α
  /-- The final value routed to the requested output wire. -/
  result : α

/-- The numerical values of the operand registers. -/
def carryWireOperands (n wire : ℕ) : CarryWireOperands ℕ :=
  let row := wire % carryBankSize n / n
  let col := wire % carryBankSize n % n
  let lower := 2 * col
  let upper := lower + 1
  ⟨wire, col, n + col, carryWire n 1 row lower, carryWire n 1 row upper,
    carryWire n 2 row lower, carryWire n 2 row upper, carryWire n 3 row col,
    carryWire n 5 0 col, carryWire n 4 0 col, carryWire n 1 col 0, carryWire n 4 0 wire⟩

/-- Select a constant, unary, or binary operation from the compact adder control fields. -/
def carryChoose {α β : Type} (constant : Bool → β) (copy neg : α → β)
    (conj disj : α → α → β) (r : CarryWireOperands α)
    (stage bank : ℕ) (belowCutoff resultWire : Bool) : β :=
  match stage with
  | 0 =>
    match bank with
    | 0 => copy r.self
    | 1 => if belowCutoff then conj r.left r.right else constant false
    | 2 => if belowCutoff then disj r.left r.right else constant true
    | _ => constant false
  | 1 =>
    match bank with
    | 0 => copy r.self
    | 1 => copy r.upperGenerate
    | 2 => conj r.upperPropagate r.lowerPropagate
    | 3 => conj r.upperPropagate r.lowerGenerate
    | _ => constant false
  | 2 =>
    match bank with
    | 0 | 2 => copy r.self
    | 1 => disj r.self r.product
    | _ => constant false
  | 3 =>
    if bank = 4 then disj r.left r.right
    else if bank = 5 then conj r.left r.right else copy r.self
  | 4 | 7 => if bank = 5 then neg r.self else copy r.self
  | 5 | 8 => if bank = 4 then conj r.self r.xorMask else copy r.self
  | 6 =>
    if bank = 4 then disj r.xorValue r.carry
    else if bank = 5 then conj r.xorValue r.carry else copy r.self
  | _ => if resultWire then copy r.result else copy r.self

/-- Select one gate word from the operand registers and the bounded control fields. -/
def carryGateSelection {α : Type} (bits : α → List Bool) (r : CarryWireOperands α)
    (stage bank : ℕ) (belowCutoff resultWire : Bool) : List Bool :=
  carryChoose (fun b => [false, false, b]) (fun a => [false, true, false] ++ bits a)
    (fun a => [false, true, true] ++ bits a)
    (fun a b => [true, false, false] ++ pair (bits a) (bits b))
    (fun a b => [true, false, true] ++ pair (bits a) (bits b)) r
    stage bank belowCutoff resultWire

private theorem carrySelection_bank_lt {n wire : ℕ} (positive : 0 < n)
    (fit : wire < carryWidth n) : wire / carryBankSize n < 7 :=
  (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.mul_pos (by decide) positive) positive)).2
    fit

private theorem carrySelection_load (n wire : ℕ) (positive : 0 < n)
    (fit : wire < carryWidth n) :
    carryGateSelection Nat.bits (carryWireOperands n wire) 0 (wire / carryBankSize n)
        (decide (wire % carryBankSize n % n < wire % carryBankSize n / n))
        (decide (wire < n)) = (carryLoadGate n wire).word := by
  have bankRange := carrySelection_bank_lt positive fit
  simp only [carryGateSelection, carryChoose, carryLoadGate]
  generalize wire / carryBankSize n = bank at bankRange ⊢
  interval_cases bank <;>
    by_cases cutoff : wire % carryBankSize n % n < wire % carryBankSize n / n <;>
      simp [carryWireOperands, AddressedGate.word, cutoff]

private theorem carrySelection_first (n wire : ℕ) (positive : 0 < n)
    (fit : wire < carryWidth n) :
    carryGateSelection Nat.bits (carryWireOperands n wire) 1 (wire / carryBankSize n)
        (decide (wire % carryBankSize n % n < wire % carryBankSize n / n))
        (decide (wire < n)) = (carryProductFirstGate n wire).word := by
  have bankRange := carrySelection_bank_lt positive fit
  simp only [carryGateSelection, carryChoose, carryProductFirstGate]
  generalize wire / carryBankSize n = bank at bankRange ⊢
  interval_cases bank <;> rfl

private theorem carrySelection_second (n wire : ℕ) :
    carryGateSelection Nat.bits (carryWireOperands n wire) 2 (wire / carryBankSize n)
        (decide (wire % carryBankSize n % n < wire % carryBankSize n / n))
        (decide (wire < n)) = (carryProductSecondGate n wire).word := by
  unfold carryGateSelection carryChoose carryProductSecondGate
  dsimp only
  generalize wire / carryBankSize n = bank
  cases bank with
  | zero => rfl
  | succ bank =>
    cases bank with
    | zero => rfl
    | succ bank => cases bank <;> rfl

private theorem carrySelection_tail (n wire phase : ℕ) (inside : phase < 7) :
    carryGateSelection Nat.bits (carryWireOperands n wire) (3 + phase) (wire / carryBankSize n)
        (decide (wire % carryBankSize n % n < wire % carryBankSize n / n))
        (decide (wire < n)) = (carrySumGate n phase wire).word := by
  interval_cases phase <;>
    simp [carryGateSelection, carryChoose, carryWireOperands, carrySumGate, wordXorGate,
      AddressedGate.word]
  all_goals split <;> (try split) <;> simp_all
  all_goals
    obtain ⟨left, right⟩ := ‹_ ∧ _›
    simp_all

end RelativizedClasses
