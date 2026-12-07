import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.ConvolutionProducts
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Subtract

/-! # Coordinate sums and differences after the four Gaussian products -/

namespace RelativizedClasses

open Polynomial
open scoped Polynomial

/-- The first coefficient blocks are real and the subsequent blocks are imaginary. -/
def gaussianCombineImag (q block : ℕ) : Bool := decide (2 ^ q ≤ block)

/-- Number the four product arms in coordinate order. -/
def gaussianCombineArm (imag second : Bool) : Fin 4 :=
  if imag then if second then 2 else 1 else if second then 3 else 0

/-- Read one coordinate product as an ordinary modular polynomial. -/
noncomputable def gaussianCoordinateProduct {q : ℕ} (p r : GaussianModPolynomial q)
    (imag second : Bool) : (ZMod (2 ^ (2 ^ q)))[X] :=
  let arm := gaussianCombineArm imag second
  PolynomialSystems.QuadraticComponents.componentPolynomial (gaussLeftComponent arm) p *
    PolynomialSystems.QuadraticComponents.componentPolynomial (gaussRightComponent arm) r

/-- One word adder per coefficient and component. -/
abbrev gaussianCombineBank (q : ℕ) : LayerSchedule := (carryAdderSchedule q).replicate (2 * 2 ^ q)

/-- The real difference uses the complement of the first operand. -/
def gaussianCombineRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let W := (carryAdderSchedule q).width
  let block := wire / W
  let bit := wire % W
  let imag := gaussianCombineImag q block
  if bit < 2 * n then
    let arm := gaussianCombineArm imag (decide (n ≤ bit))
    let address := arm.val * (convolutionSeparated q).width + ((block % n) * n + bit % n)
    if imag = false ∧ bit < n then .neg address else .copy address
  else .constant false

/-- The first bank is complemented again to return real differences. -/
def gaussianCombineFinalRoute (q wire : ℕ) : AddressedGate :=
  if gaussianCombineImag q (wire / (carryAdderSchedule q).width) then .copy wire else .neg wire

/-- Finish the independent real and imaginary coefficient words. -/
abbrev gaussianCombineStage (q : ℕ) : LayerSchedule :=
  ((gaussianConvolutionProducts q).routeInto (gaussianCombineBank q) (gaussianCombineRoute
    q)).routeInto
    (bitSource ((2 * 2 ^ q) * (carryAdderSchedule q).width)) (gaussianCombineFinalRoute q)

private abbrev complementWord {q : ℕ} (x : ZMod (2 ^ (2 ^ q))) := -x - 1

private noncomputable def gaussianCombinePacked {q : ℕ} (p r : GaussianModPolynomial q)
    (block : Fin (2 * 2 ^ q)) : Fin (carryAdderSchedule q).literalCount → Bool :=
  let imag := gaussianCombineImag q block.val
  let j := block.val % (2 ^ q)
  let a := (gaussianCoordinateProduct p r imag false).coeff j
  let b := (gaussianCoordinateProduct p r imag true).coeff j
  carryInputs (modularBit (if imag then a else complementWord a)) (modularBit b)

private theorem gaussianProductRead {q : ℕ} (p r : GaussianModPolynomial q)
    (imag second : Bool) (j i : Fin (2 ^ q)) :
    (gaussianConvolutionProducts q).contents (carryInputs (gaussianPolynomialBits p)
      (gaussianPolynomialBits r))
      (gaussianConvolutionProducts q).depth
      ((gaussianCombineArm imag second).val * (convolutionSeparated q).width + (j.val * 2 ^
        q + i.val)) =
        modularBit ((gaussianCoordinateProduct p r imag second).coeff j.val) i := by
  have h := gaussianConvolutionProducts_contents p r (gaussianCombineArm imag second)
    (polynomialPrefixAddress j i)
  rw [polynomialPrefixBits_at] at h
  exact h

private theorem gaussianCombineRoute_bit {q : ℕ} (p r : GaussianModPolynomial q)
    (block : Fin (2 * 2 ^ q)) (bit : Fin (carryAdderSchedule q).width) :
    (gaussianCombineRoute q (block.val * (carryAdderSchedule q).width + bit.val)).eval
      ((gaussianConvolutionProducts q).contents (carryInputs (gaussianPolynomialBits p)
        (gaussianPolynomialBits r))
        (gaussianConvolutionProducts q).depth) =
      if h : bit.val < (carryAdderSchedule q).literalCount then
        gaussianCombinePacked p r block ⟨bit.val, h⟩ else false := by
  let imag := gaussianCombineImag q block.val
  let j : Fin (2 ^ q) := ⟨block.val % (2 ^ q), Nat.mod_lt _ (Nat.two_pow_pos q)⟩
  unfold gaussianCombineRoute
  simp only [block_address_div block bit, block_address_mod block bit]
  by_cases h : bit.val < 2 * 2 ^ q
  · rw [ite_eq_left h, dite_eq_left h]
    by_cases hb : bit.val < 2 ^ q
    · have hn : ¬ 2 ^ q ≤ bit.val := Nat.not_le_of_gt hb
      simp only [gaussianCombinePacked, carryInputs]
      rw [dite_eq_left hb]
      simp only [hn, decide_false, Nat.mod_eq_of_lt hb, hb, and_true]
      have hh := gaussianProductRead p r imag false j ⟨bit.val, hb⟩
      by_cases hm : imag = true
      · simp only [show gaussianCombineImag q block.val = true from hm, Bool.true_eq_false,
        ite_false,
          ite_true, AddressedGate.eval]
        simpa only [hm] using hh
      · have hm' : imag = false := Bool.eq_false_iff.mpr hm
        simp only [show gaussianCombineImag q block.val = false from hm', Bool.false_eq_true,
          ite_true, ite_false,
          AddressedGate.eval, modularBit_complement]
        simpa only [hm'] using congrArg Bool.not hh
    · have hh : 2 ^ q ≤ bit.val := Nat.le_of_not_gt hb
      have hh' : bit.val - 2 ^ q < 2 ^ q := by omega
      have hm : bit.val % 2 ^ q = bit.val - 2 ^ q := by
        conv_lhs => rw [show bit.val = 2 ^ q + (bit.val - 2 ^ q) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hh']
      simp only [gaussianCombinePacked, carryInputs]
      rw [dite_eq_right hb]
      simp only [hh, decide_true, hb, and_false, ite_false, AddressedGate.eval, hm]
      exact gaussianProductRead p r imag true j ⟨bit.val - 2 ^ q, hh'⟩
  · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]

private theorem gaussianCombineRoute_packed {q : ℕ} (p r : GaussianModPolynomial q) :
    (fun w : Fin (gaussianCombineBank q).literalCount =>
      (gaussianCombineRoute q w.val).eval ((gaussianConvolutionProducts q).contents
        (carryInputs (gaussianPolynomialBits p) (gaussianPolynomialBits r))
        (gaussianConvolutionProducts q).depth)) =
      (carryAdderSchedule q).packBlocks (gaussianCombinePacked p r) := by
  funext wire
  obtain ⟨block, bit, hw⟩ := exists_block_address wire
  simp only [LayerSchedule.packBlocks, hw, block_address_div block bit, block_address_mod block bit]
  exact gaussianCombineRoute_bit p r block bit

private theorem gaussianCombineValue {q : ℕ} (p r : GaussianModPolynomial q)
    (imag : Bool) (j : ℕ) (bit : Fin (2 ^ q)) :
    let a := (gaussianCoordinateProduct p r imag false).coeff j
    let b := (gaussianCoordinateProduct p r imag true).coeff j
    modularBit ((if imag then a else complementWord a) + b) bit =
      if imag then modularBit (PolynomialSystems.QuadraticComponents.component true ((p *
        r).coeff j)) bit
      else !(modularBit (PolynomialSystems.QuadraticComponents.component false ((p * r).coeff
        j)) bit) := by
  cases imag
  · rw [PolynomialSystems.QuadraticComponents.component_false,
    PolynomialSystems.QuadraticComponents.coeff_gaussianProduct_real, coeff_sub]
    let a := (gaussianCoordinateProduct p r false false).coeff j
    let b := (gaussianCoordinateProduct p r false true).coeff j
    change modularBit (complementWord a + b) bit = !(modularBit (a - b) bit)
    rw [← modularBit_complement]
    congr 1
    ring
  · rw [PolynomialSystems.QuadraticComponents.component_true,
    PolynomialSystems.QuadraticComponents.coeff_gaussianProduct_imag, coeff_add]
    rfl

/-- The combined word equals the selected coordinate of the Gaussian product. -/
theorem gaussianCombineStage_contents {q : ℕ} (p r : GaussianModPolynomial q)
    (block : Fin (2 * 2 ^ q)) (bit : Fin (2 ^ q)) :
    (gaussianCombineStage q).contents (carryInputs (gaussianPolynomialBits p)
      (gaussianPolynomialBits r))
      (gaussianCombineStage q).depth
      (block.val * (carryAdderSchedule q).width + bit.val) =
      modularBit (PolynomialSystems.QuadraticComponents.component (gaussianCombineImag q block.val)
        ((p * r).coeff (block.val % (2 ^ q)))) bit := by
  let A := carryAdderSchedule q
  let k : Fin A.width := ⟨bit.val, bit.isLt.trans_le A.resultCount_le⟩
  let pos : Fin ((2 * 2 ^ q) * A.width) := ⟨block.val * A.width + k.val, block_address_lt block k⟩
  let imag := gaussianCombineImag q block.val
  rw [LayerSchedule.routeInto_contents]
  change (bitSource _).contents _ 0 pos.val = _
  rw [bitSource_contents]
  have hpos : pos.val / (carryAdderSchedule q).width = block.val := block_address_div block k
  simp only [gaussianCombineFinalRoute, hpos]
  have h :
      ((gaussianConvolutionProducts q).routeInto (gaussianCombineBank q) (gaussianCombineRoute
        q)).contents
        (carryInputs (gaussianPolynomialBits p) (gaussianPolynomialBits r))
        ((gaussianConvolutionProducts q).routeInto (gaussianCombineBank q) (gaussianCombineRoute
          q)).depth
        pos.val =
        if imag then modularBit (PolynomialSystems.QuadraticComponents.component true ((p * r).coeff
          (block.val % 2 ^ q))) bit
        else !(modularBit (PolynomialSystems.QuadraticComponents.component false ((p * r).coeff
          (block.val % 2 ^ q))) bit) := by
    rw [LayerSchedule.routeInto_contents, gaussianCombineRoute_packed]
    change (A.replicate (2 * 2 ^ q)).contents (A.packBlocks (gaussianCombinePacked p r))
      A.depth (block.val * A.width + k.val) = _
    rw [A.replicate_contents (gaussianCombinePacked p r) A.depth block k,
      ← A.eval_eq_contents _ bit, gaussianCombinePacked, carryAdder_modularBit]
    exact gaussianCombineValue p r imag (block.val % 2 ^ q) bit
  by_cases hb : imag = true
  · simp only [show gaussianCombineImag q block.val = true from hb, ite_true, AddressedGate.eval]
    simpa only [hb, ite_true] using h
  · have hf : imag = false := Bool.eq_false_iff.mpr hb
    simp only [show gaussianCombineImag q block.val = false from hf, Bool.false_eq_true, ite_false,
      AddressedGate.eval]
    simpa only [hf, Bool.false_eq_true, ite_false, Bool.not_not] using congrArg Bool.not h

end RelativizedClasses
