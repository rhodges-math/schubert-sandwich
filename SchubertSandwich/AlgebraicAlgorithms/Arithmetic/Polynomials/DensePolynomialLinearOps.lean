import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionSeparated
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs
import Mathlib.Algebra.Polynomial.Coeff

/-! # Coefficientwise addition and subtraction on dense polynomial words -/

namespace RelativizedClasses

open Polynomial Complexity PolynomialSystems.Berkowitz
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A coefficient uses a carry adder or its subtraction counterpart. -/
abbrev polynomialCoefficientOp (q : ℕ) (subtraction : Bool) : LayerSchedule :=
  if subtraction then wordSubtractSchedule q else carryAdderSchedule q

/-- Pull the two coefficients of the same degree into adjacent operand words. -/
def polynomialCoefficientOpRoute (q : ℕ) (subtraction : Bool) (wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let width := (polynomialCoefficientOp q subtraction).width
  let j := wire / width
  let bit := wire % width
  if bit < n then .copy (j * n + bit)
  else if bit < 2 * n then .copy (n * n + (j * n + (bit - n)))
  else .constant false

/-- Run one modular addition or subtraction circuit for each coefficient of the two input
prefixes. -/
abbrev polynomialCoefficientOpBank (q : ℕ) (subtraction : Bool) : LayerSchedule :=
  (convolutionSeparatedSource q).routeInto ((polynomialCoefficientOp q subtraction).replicate
    (2 ^ q))
    (polynomialCoefficientOpRoute q subtraction)

/-- Gather the low output word in each coefficient block. -/
def polynomialCoefficientOpOutput (q : ℕ) (subtraction : Bool) (wire : ℕ) : AddressedGate :=
  .copy (wire / 2 ^ q * (polynomialCoefficientOp q subtraction).width + wire % 2 ^ q)

/-- Collect the modular sums or differences in one contiguous output prefix. -/
abbrev densePolynomialLinearOp (q : ℕ) (subtraction : Bool) : LayerSchedule :=
  (polynomialCoefficientOpBank q subtraction).routeInto (bitSource (2 ^ q * 2 ^ q))
    (polynomialCoefficientOpOutput q subtraction)

private theorem polynomialCoefficientOp_literal (q : ℕ) (subtraction : Bool) :
    (polynomialCoefficientOp q subtraction).literalCount = 2 * 2 ^ q := by
  cases subtraction <;> rfl

private theorem polynomialCoefficientOp_result (q : ℕ) (subtraction : Bool) :
    (polynomialCoefficientOp q subtraction).resultCount = 2 ^ q := by
  cases subtraction <;> rfl

private theorem polynomialCoefficientOpRoute_pack {q : ℕ} (subtraction : Bool)
    (p r : (Word q)[X]) :
    let S := polynomialCoefficientOp q subtraction
    let x := carryInputs (polynomialPrefixBits p) (polynomialPrefixBits r)
    (fun wire : Fin (S.replicate (2 ^ q)).literalCount =>
      (polynomialCoefficientOpRoute q subtraction wire.val).eval
        ((convolutionSeparatedSource q).contents x 0)) =
      S.packBlocks (fun j => binaryWordInputs (polynomialCoefficientOp_literal q subtraction)
        (p.coeff j.val) (r.coeff j.val)) := by
  intro S x
  funext wire
  obtain ⟨j, bit, hw⟩ := exists_block_address wire
  have hlit := polynomialCoefficientOp_literal q subtraction
  have hW : (polynomialCoefficientOp q subtraction).width = S.width := rfl
  simp only [polynomialCoefficientOpRoute, LayerSchedule.packBlocks, hw, hW,
    block_address_div j bit,
    block_address_mod j bit]
  by_cases h : bit.val < 2 * 2 ^ q
  · have hb : bit.val < S.literalCount := hlit ▸ h
    rw [dite_eq_left hb]
    by_cases hp : bit.val < 2 ^ q
    · rw [ite_eq_left hp, AddressedGate.eval]
      let i := polynomialPrefixAddress j ⟨bit.val, hp⟩
      let pos : Fin (2 * (2 ^ q * 2 ^ q)) := i.castLE (Nat.le_mul_of_pos_left _ (by decide))
      change (convolutionSeparatedSource q).contents x 0 pos.val = _
      rw [bitSource_contents]
      simp only [x, pos, Fin.val_castLE, carryInputs, dite_eq_left i.isLt,
        binaryWordInputs, Fin.val_cast, dite_eq_left hp]
      exact polynomialPrefixBits_at p j ⟨bit.val, hp⟩
    · rw [ite_eq_right hp, ite_eq_left h, AddressedGate.eval]
      let i := polynomialPrefixAddress j ⟨bit.val - 2 ^ q, by omega⟩
      let N := 2 ^ q * 2 ^ q
      let pos : Fin (2 * N) := ⟨N + i.val, by have hi := i.isLt; omega⟩
      have hpos : ¬ N + i.val < 2 ^ q * 2 ^ q := by change ¬ N + i.val < N; omega
      have hsub : N + i.val - 2 ^ q * 2 ^ q = i.val := Nat.add_sub_cancel_left N i.val
      change (convolutionSeparatedSource q).contents x 0 pos.val = _
      rw [bitSource_contents]
      simp only [x, pos, carryInputs, dite_eq_right hpos, hsub,
        binaryWordInputs, Fin.val_cast, dite_eq_right hp]
      exact polynomialPrefixBits_at r j ⟨bit.val - 2 ^ q, by omega⟩
  · have hp : ¬ bit.val < 2 ^ q := by omega
    have hb : ¬ bit.val < S.literalCount := hlit ▸ h
    rw [ite_eq_right hp, ite_eq_right h, dite_eq_right hb, AddressedGate.eval]

/-- Every output word is the same coefficient of the sum or difference. -/
theorem densePolynomialLinearOp_eval {q : ℕ} (subtract : Bool) (p r : (Word q)[X])
    (j bit : Fin (2 ^ q)) :
    (densePolynomialLinearOp q subtract).circuit.eval
      (carryInputs (polynomialPrefixBits p) (polynomialPrefixBits r)) (polynomialPrefixAddress
        j bit) =
      modularBit ((if subtract then p - r else p + r).coeff j.val) bit := by
  let S := polynomialCoefficientOp q subtract
  let i : Fin S.resultCount := Fin.cast (polynomialCoefficientOp_result q subtract).symm bit
  let k : Fin S.width := i.castLE S.resultCount_le
  let args (j : Fin (2 ^ q)) : Fin S.literalCount → Bool :=
    binaryWordInputs (polynomialCoefficientOp_literal q subtract) (p.coeff j.val) (r.coeff j.val)
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    polynomialCoefficientOpOutput, polynomialPrefixAddress, block_address_div j bit,
    block_address_mod j bit, AddressedGate.eval, LayerSchedule.routeInto_contents,
    polynomialCoefficientOpRoute_pack]
  change (S.replicate (2 ^ q)).contents (S.packBlocks args) S.depth (j.val * S.width + k.val) = _
  refine (S.replicate_contents args S.depth j k).trans ((S.eval_eq_contents (args j)
    i).symm.trans ?_)
  cases subtract
  · rw [ite_eq_right Bool.false_ne_true, Polynomial.coeff_add]
    exact carryAdder_modularBit _ _ bit
  · rw [ite_eq_left rfl, Polynomial.coeff_sub]
    exact wordSubtractSchedule_eval _ _ bit

/-- Coefficientwise operations share the routing arithmetic of dense convolution. -/
theorem densePolynomialLinearOpDirectory {q : List Bool → ℕ} (hq : UnaryFn q) (subtraction : Bool) :
    LayerDirectory (fun x => densePolynomialLinearOp (q x) subtraction) := by
  let n := DirectoryNat.twoPow hq
  have S : LayerDirectory (fun x => polynomialCoefficientOp (q x) subtraction) := by
    cases subtraction
    · exact carryAdderDirectory hq
    · exact wordSubtractDirectory hq
  apply ((LayerDirectory.source ((DirectoryNat.constant 2).mul (n.mul n))).routeInto
    (S.replicate n) ?_).routeInto (LayerDirectory.source (n.mul n))
  · intro shape layer wire hf _ hw
    let N := n.comp hf
    exact .copy (((hw.div N).mul (S.width.comp hf)).add (hw.mod N))
  · intro shape layer wire hf _ hw
    let N := n.comp hf
    let W := S.width.comp hf
    let j := hw.div W
    let bit := hw.mod W
    exact .branch (bit.lt N) (.copy ((j.mul N).add bit))
      (.branch (bit.lt ((DirectoryNat.constant 2).mul N))
        (.copy ((N.mul N).add ((j.mul N).add (bit.sub N)))) (DirectoryGate.constant false))

end RelativizedClasses
