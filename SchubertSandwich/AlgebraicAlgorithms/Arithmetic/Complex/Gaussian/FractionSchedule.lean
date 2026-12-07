import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionTerms
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames

/-! # Exact word circuits for Gaussian fraction operations -/

namespace RelativizedClasses

open PolynomialSystems Finset
open scoped BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The six input slots bear the three sequential words of each operand. -/
abbrev gaussianFractionSource (q : ℕ) : LayerSchedule := bitSource (6 * 2 ^ q)

/-- Load the two exact integer fractions into their modular words. -/
def gaussianFractionInputs {q : ℕ} (x y : GaussianFraction) :
    Fin (gaussianFractionSource q).literalCount → Bool :=
  (bitSource (2 ^ q)).packBlocks (fun slot : Fin 6 =>
    modularBit (gaussianFractionInputWord x y slot.val : Word q))

/-- Read an addressed real, imaginary, or denominator bit from the source. -/
theorem gaussianFractionSource_read {q : ℕ} (x y : GaussianFraction) (slot : ℕ) (bit : Fin
    (2 ^ q)) :
    (gaussianFractionSource q).contents (gaussianFractionInputs x y) 0 (slot * 2 ^ q + bit.val) =
      modularBit (gaussianFractionInputWord x y slot : Word q) bit := by
  by_cases hs : slot < 6
  · let i : Fin 6 := ⟨slot, hs⟩
    let w : Fin (6 * 2 ^ q) := ⟨slot * 2 ^ q + bit.val, block_address_lt i bit⟩
    change (bitSource _).contents _ 0 w.val = _
    rw [bitSource_contents]
    change _ = modularBit (gaussianFractionInputWord x y i.val : Word q) bit
    have hd : (slot * 2 ^ q + bit.val) / (2 ^ q) = slot := block_address_div i bit
    have hm : (slot * 2 ^ q + bit.val) % (2 ^ q) = bit.val := block_address_mod i bit
    simp only [gaussianFractionInputs, w, LayerSchedule.packBlocks, hd, hm, dite_eq_left bit.isLt]
    rfl
  · have hbig : 6 * 2 ^ q ≤ slot * 2 ^ q + bit.val :=
      (Nat.mul_le_mul_right _ (le_of_not_gt hs)).trans (Nat.le_add_right _ _)
    have hz : gaussianFractionInputWord x y slot = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hs)
      rw [hk, Nat.add_comm]
      rfl
    rw [LayerSchedule.contents, dite_eq_right (not_lt.mpr hbig), hz]
    simp only [Int.cast_zero, modularBit, ZMod.val_zero, Nat.zero_testBit]

/-- A factor is a source word or a fixed bit of 0, 1 or −1. -/
def fractionOperandGate (q : ℕ) (o : FractionWordOperand) (bit : ℕ) : AddressedGate :=
  match o with
  | .source slot => .copy (slot * 2 ^ q + bit)
  | .zero => .constant false
  | .one => .constant (decide (bit = 0))
  | .negOne => .constant true

private theorem fractionOperandGate_eval {q : ℕ} (x y : GaussianFraction) (o : FractionWordOperand)
    (bit : Fin (2 ^ q)) :
    (fractionOperandGate q o bit.val).eval
      ((gaussianFractionSource q).contents (gaussianFractionInputs x y) 0) =
      modularBit (o.value (fun slot => (gaussianFractionInputWord x y slot : Word q))) bit := by
  cases o with
  | source slot => exact gaussianFractionSource_read x y slot bit
  | zero => simp [fractionOperandGate, FractionWordOperand.value, AddressedGate.eval, modularBit]
  | one => exact (modularBit_one bit).symm
  | negOne =>
    have h := modularBit_complement (0 : Word q) bit
    change modularBit (-(0 : Word q) - 1) bit = _ at h
    simpa only [fractionOperandGate, FractionWordOperand.value, AddressedGate.eval, neg_zero,
      zero_sub,
      modularBit, ZMod.val_zero, Nat.zero_testBit, Bool.not_false] using h.symm

/-- The exhaustive factor schedule makes every output word independently. -/
abbrev gaussianFractionTensor (q : ℕ) (op : GaussianFractionOperation) : LayerSchedule :=
  wordProductSums (gaussianFractionSource q) q
    (wordProductFactorRoute q (fun row term factor => fractionOperandGate q (op.factor row
      term factor)))

/-- Gather the three output words in standard fraction order. -/
abbrev gaussianFractionSchedule (q : ℕ) (op : GaussianFractionOperation) : LayerSchedule :=
  (gaussianFractionTensor q op).routeInto (bitSource (3 * 2 ^ q))
    (fun wire => .copy (wire / (2 ^ q) * (wordSumSchedule q).width + wire % (2 ^ q)))

/-- The ring casts commute with the fraction's arithmetic expressions. -/
private theorem fractionOperand_value_cast {q : ℕ} (x y : GaussianFraction)
    (o : FractionWordOperand) :
    o.value (fun slot => (gaussianFractionInputWord x y slot : Word q)) =
      ((o.value (R := ℤ) (gaussianFractionInputWord x y) : ℤ) : Word q) := by
  cases o <;> simp [FractionWordOperand.value]

/-- The result has the three words of the requested fraction, including the exact
unreduced denominator. -/
theorem gaussianFractionSchedule_eval {q : ℕ} (hq : 3 ≤ 2 ^ q) (op : GaussianFractionOperation)
    (x y : GaussianFraction) (hn : op = .reciprocal → 0 < x.squaredNumeratorNorm)
    (row : Fin 3) (bit : Fin (2 ^ q)) :
    (gaussianFractionSchedule q op).circuit.eval (gaussianFractionInputs x y)
      ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩ =
      modularBit (gaussianFractionInputWord
        (match op with | .add => x.add y | .mul => x.mul y | .reciprocal => x.inv) y row.val
          : Word q) bit := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    AddressedGate.eval]
  simp only [block_address_div row bit, block_address_mod row bit]
  let j : Fin (2 ^ q) := row.castLE hq
  have run := wordProductSums_routedContents (source := gaussianFractionSource q)
    (factor := fun row term factor => fractionOperandGate q (op.factor row term factor))
    (gaussianFractionInputs x y)
    (fun row term factor => (op.factor row term factor).value
      (fun slot => (gaussianFractionInputWord x y slot : Word q)))
    (fun row term f i => fractionOperandGate_eval x y (op.factor row.val term.val f.val) i) j bit
  refine run.trans ?_
  congr 1
  have hcast := congrArg (fun z : ℤ => (z : Word q)) (fractionWordTerms_exact op x y hn hq row)
  simp only [Int.cast_sum, Int.cast_prod, ← fractionOperand_value_cast] at hcast
  exact hcast

end RelativizedClasses
