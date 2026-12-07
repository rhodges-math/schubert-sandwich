import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.Layout
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.IndexedCarries

/-! # A layered Boolean circuit for simultaneous carry reductions -/

namespace RelativizedClasses

/-- Load each carry block from the two input words, masking positions at or above the cutoff. -/
def carryLoadGate (n wire : ℕ) : AddressedGate :=
  let bank := wire / carryBankSize n
  let offset := wire % carryBankSize n
  let cutoff := offset / n
  let bit := offset % n
  match bank with
  | 0 => .copy wire
  | 1 => if bit < cutoff then .conj bit (n + bit) else .constant false
  | 2 => if bit < cutoff then .disj bit (n + bit) else .constant true
  | _ => .constant false

/-- Compute the term `upper.propagate && lower.generate` in a separate register. -/
def carryProductFirstGate (n wire : ℕ) : AddressedGate :=
  let bank := wire / carryBankSize n
  let offset := wire % carryBankSize n
  let cutoff := offset / n
  let bit := offset % n
  let lower := 2 * bit
  let upper := lower + 1
  match bank with
  | 0 => .copy wire
  | 1 => .copy (carryWire n 1 cutoff upper)
  | 2 => .conj (carryWire n 2 cutoff upper) (carryWire n 2 cutoff lower)
  | 3 => .conj (carryWire n 2 cutoff upper) (carryWire n 1 cutoff lower)
  | _ => .constant false

/-- Finish the carry product by taking the disjunction with the upper block's own generate bit. -/
def carryProductSecondGate (n wire : ℕ) : AddressedGate :=
  let bank := wire / carryBankSize n
  let offset := wire % carryBankSize n
  let cutoff := offset / n
  let bit := offset % n
  match bank with
  | 0 => .copy wire
  | 1 => .disj wire (carryWire n 3 cutoff bit)
  | 2 => .copy wire
  | _ => .constant false

/-- A schedule with one load and two instruction layers per balanced product round. -/
abbrev carryReductionSchedule (q : ℕ) : LayerSchedule where
  width := carryWidth (2 ^ q)
  depth := 2 * q + 1
  literalCount := 2 * 2 ^ q
  resultCount := carryWidth (2 ^ q)
  literalCount_le := carry_inputs_le_width (Nat.pow_pos (by decide))
  resultCount_le := le_rfl
  gate layer wire :=
    if layer = 0 then carryLoadGate (2 ^ q) wire
    else if layer % 2 = 1 then carryProductFirstGate (2 ^ q) wire
    else carryProductSecondGate (2 ^ q) wire

/-- Read a block's generate and propagate bits at the same cutoff and column. -/
def carryRegisterBlock (n : ℕ) (read : ℕ → Bool) (cutoff column : ℕ) : CarryBlock :=
  ⟨read (carryWire n 1 cutoff column), read (carryWire n 2 cutoff column)⟩

private theorem carryLoad_generate {n cutoff column : ℕ} (hr : cutoff < n) (hc : column < n) :
    carryLoadGate n (carryWire n 1 cutoff column) =
      if column < cutoff then .conj column (n + column) else .constant false := by
  have hrow : cutoff < n + n := by omega
  simp only [carryLoadGate, carryWire_bank hrow hc, carryWire_row hrow hc, carryWire_col hrow hc]

private theorem carryLoad_propagate {n cutoff column : ℕ} (hr : cutoff < n) (hc : column < n) :
    carryLoadGate n (carryWire n 2 cutoff column) =
      if column < cutoff then .disj column (n + column) else .constant true := by
  have hrow : cutoff < n + n := by omega
  simp only [carryLoadGate, carryWire_bank hrow hc, carryWire_row hrow hc, carryWire_col hrow hc]

/-- At the initial carry layer, masked columns begin with the identity block. -/
theorem carryLoadedBlock {n cutoff column : ℕ} (hr : cutoff < n) (hc : column < n)
    (input : ℕ → Bool) :
    carryRegisterBlock n (fun wire => (carryLoadGate n wire).eval input) cutoff column =
      if column < cutoff then CarryBlock.ofBitsOr (input column) (input (n + column)) else 1 := by
  simp only [carryRegisterBlock, carryLoad_generate hr hc, carryLoad_propagate hr hc]
  by_cases h : column < cutoff
  · simp only [h, ite_true, CarryBlock.ofBitsOr, AddressedGate.eval]
  · simp only [h, ite_false, AddressedGate.eval]; rfl

end RelativizedClasses
