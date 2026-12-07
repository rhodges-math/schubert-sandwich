import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionSeparated
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.QuadraticProjection

/-! # Parallel coordinate products of two modular Gaussian polynomials -/

namespace RelativizedClasses

open Polynomial
open scoped Polynomial

/-- The real and imaginary coefficient arrays occupy consecutive prefixes. -/
abbrev GaussianModPolynomial (q : ℕ) :=
  (QuadraticAlgebra (ZMod (2 ^ (2 ^ q))) (-1) 0)[X]

/-- The component arrays are packed real part first. -/
noncomputable def gaussianPolynomialBits {q : ℕ} (p : GaussianModPolynomial q) :
    Fin (2 * (2 ^ q * 2 ^ q)) → Bool :=
  carryInputs (polynomialPrefixBits (PolynomialSystems.QuadraticComponents.componentPolynomial
    false p))
    (polynomialPrefixBits (PolynomialSystems.QuadraticComponents.componentPolynomial true p))

/-- Read one component's polynomial prefix from the Gaussian encoding. -/
theorem gaussianPolynomialBits_at {q : ℕ} (p : GaussianModPolynomial q)
    (imag : Bool) (i : Fin (2 ^ q * 2 ^ q)) :
    gaussianPolynomialBits p ⟨imag.toNat * (2 ^ q * 2 ^ q) + i.val, by
      cases imag <;> simp <;> omega⟩ =
      polynomialPrefixBits (PolynomialSystems.QuadraticComponents.componentPolynomial imag
        p) i := by
  cases imag
  · simp [gaussianPolynomialBits, carryInputs, i.isLt]
  · have h : ¬ 2 ^ q * 2 ^ q + i.val < 2 ^ q * 2 ^ q := by omega
    simp [gaussianPolynomialBits, carryInputs, h]

/-- The two operands each carry both component prefixes. -/
abbrev gaussianConvolutionSource (q : ℕ) : LayerSchedule :=
  bitSource (2 * (2 * (2 ^ q * 2 ^ q)))

/-- Compute four independent products in real/imaginary coordinate order. -/
abbrev gaussianConvolutionArms (q : ℕ) : LayerSchedule :=
  (convolutionSeparated q).replicate 4

/-- Choose the two coordinate banks for one arm of the convolution. -/
def gaussianConvolutionRoute (q wire : ℕ) : AddressedGate :=
  let bits := 2 ^ q * 2 ^ q
  let width := (convolutionSeparated q).width
  let slot := wire / width
  let localBit := wire % width
  if localBit < bits then .copy ((slot / 2) * bits + localBit)
  else if localBit < 2 * bits then
    .copy (2 * bits + (slot % 2) * bits + (localBit - bits))
  else .constant false

/-- The four ordinary convolution results occupy disjoint register blocks. -/
abbrev gaussianConvolutionProducts (q : ℕ) : LayerSchedule :=
  (gaussianConvolutionSource q).routeInto (gaussianConvolutionArms q)
    (gaussianConvolutionRoute q)

/-- The first component of an arm index. -/
def gaussLeftComponent (i : Fin 4) : Bool := decide (i.val / 2 = 1)

/-- The second component of an arm index. -/
def gaussRightComponent (i : Fin 4) : Bool := decide (i.val % 2 = 1)

private theorem gaussLeftComponent_toNat (i : Fin 4) :
    (gaussLeftComponent i).toNat = i.val / 2 := by
  unfold gaussLeftComponent
  by_cases h : i.val / 2 = 1
  · simp [h]
  · have he : i.val / 2 = 0 := by have hi := i.isLt; omega
    simp [he]

private theorem gaussRightComponent_toNat (i : Fin 4) :
    (gaussRightComponent i).toNat = i.val % 2 := by
  unfold gaussRightComponent
  by_cases h : i.val % 2 = 1
  · simp [h]
  · have he : i.val % 2 = 0 := by omega
    simp [he]

private noncomputable def armOperandBits {q : ℕ} (p r : GaussianModPolynomial q) (j : Fin 4) :
    Fin (convolutionSeparated q).literalCount → Bool :=
  carryInputs
    (polynomialPrefixBits (PolynomialSystems.QuadraticComponents.componentPolynomial
      (gaussLeftComponent j) p))
    (polynomialPrefixBits (PolynomialSystems.QuadraticComponents.componentPolynomial
      (gaussRightComponent j) r))

private theorem gaussianConvolutionSource_read {q : ℕ} (p r : GaussianModPolynomial q)
    (second imag : Bool) (k : Fin (2 ^ q * 2 ^ q)) :
    (gaussianConvolutionSource q).contents (carryInputs (gaussianPolynomialBits p)
      (gaussianPolynomialBits r)) 0
      (second.toNat * (2 * (2 ^ q * 2 ^ q)) + imag.toNat * (2 ^ q * 2 ^ q) + k.val) =
        polynomialPrefixBits (PolynomialSystems.QuadraticComponents.componentPolynomial imag
          (if second then r else p)) k := by
  let N := 2 ^ q * 2 ^ q
  have h : imag.toNat * N + k.val < 2 * N := by
    have hk := k.isLt
    cases imag <;> simp <;> omega
  cases second
  · simp only [Bool.toNat_false, zero_mul, zero_add, Bool.false_eq_true, ite_false]
    let i : Fin (2 * (2 * N)) := ⟨imag.toNat * N + k.val, by omega⟩
    change (bitSource _).contents (carryInputs (gaussianPolynomialBits p)
      (gaussianPolynomialBits r)) 0 i.val = _
    rw [bitSource_contents]
    have hi : i.val < 2 * (2 ^ q * 2 ^ q) := h
    simp only [carryInputs, dite_eq_left hi]
    exact gaussianPolynomialBits_at p imag k
  · simp only [Bool.toNat_true, one_mul, ite_true, Nat.add_assoc]
    let i : Fin (2 * (2 * N)) := ⟨2 * N + (imag.toNat * N + k.val), by omega⟩
    change (bitSource _).contents (carryInputs (gaussianPolynomialBits p)
      (gaussianPolynomialBits r)) 0 i.val = _
    rw [bitSource_contents]
    have hi : ¬ i.val < 2 * (2 ^ q * 2 ^ q) := by
      change ¬ 2 * N + (imag.toNat * N + k.val) < 2 * N
      omega
    have he : i.val - 2 * (2 ^ q * 2 ^ q) = imag.toNat * N + k.val := Nat.add_sub_cancel_left _ _
    simp only [carryInputs, dite_eq_right hi, he]
    exact gaussianPolynomialBits_at r imag k

private theorem gaussianConvolutionRoute_packed {q : ℕ} (p r : GaussianModPolynomial q) :
    (fun w : Fin (gaussianConvolutionArms q).literalCount =>
      (gaussianConvolutionRoute q w.val).eval ((gaussianConvolutionSource q).contents
        (carryInputs (gaussianPolynomialBits p) (gaussianPolynomialBits r)) 0)) =
      (convolutionSeparated q).packBlocks (armOperandBits p r) := by
  funext wire
  obtain ⟨slot, k, hw⟩ := exists_block_address wire
  simp only [gaussianConvolutionRoute, LayerSchedule.packBlocks, hw, block_address_div slot k,
    block_address_mod slot k]
  by_cases h : k.val < 2 ^ q * 2 ^ q
  · have hl : k.val < (convolutionSeparated q).literalCount := by
      change k.val < 2 * (2 ^ q * 2 ^ q)
      omega
    rw [ite_eq_left h, dite_eq_left hl, AddressedGate.eval]
    simp only [armOperandBits, carryInputs, dite_eq_left h]
    have he := gaussianConvolutionSource_read p r false (gaussLeftComponent slot) ⟨k.val, h⟩
    simpa only [Bool.toNat_false, zero_mul, zero_add, gaussLeftComponent_toNat, Bool.false_eq_true,
      ite_false] using he
  · rw [ite_eq_right h]
    by_cases h' : k.val < 2 * (2 ^ q * 2 ^ q)
    · have hk : k.val - 2 ^ q * 2 ^ q < 2 ^ q * 2 ^ q := by omega
      rw [ite_eq_left h', dite_eq_left h', AddressedGate.eval]
      simp only [armOperandBits, carryInputs, dite_eq_right h]
      have he := gaussianConvolutionSource_read p r true (gaussRightComponent slot) ⟨k.val - 2
        ^ q * 2 ^ q, hk⟩
      simpa only [Bool.toNat_true, one_mul, gaussRightComponent_toNat, ite_true] using he
    · rw [ite_eq_right h', dite_eq_right h', AddressedGate.eval]

/-- Each arm returns the appropriate ordinary product coefficient bits. -/
theorem gaussianConvolutionProducts_contents {q : ℕ} (p r : GaussianModPolynomial q)
    (slot : Fin 4) (k : Fin (2 ^ q * 2 ^ q)) :
    (gaussianConvolutionProducts q).contents (carryInputs (gaussianPolynomialBits p)
      (gaussianPolynomialBits r)) (gaussianConvolutionProducts q).depth
      (slot.val * (convolutionSeparated q).width + k.val) =
      polynomialPrefixBits (PolynomialSystems.QuadraticComponents.componentPolynomial
        (gaussLeftComponent slot) p *
        PolynomialSystems.QuadraticComponents.componentPolynomial (gaussRightComponent
          slot) r) k := by
  rw [LayerSchedule.routeInto_contents, gaussianConvolutionRoute_packed]
  let C := convolutionSeparated q
  let j : Fin C.width := ⟨k.val, k.isLt.trans_le C.resultCount_le⟩
  change (C.replicate 4).contents (C.packBlocks (armOperandBits p r)) C.depth
    (slot.val * C.width + j.val) = _
  rw [C.replicate_contents (armOperandBits p r) C.depth slot j, ← C.eval_eq_contents _ k]
  exact convolutionSeparated_eval _ _ k

end RelativizedClasses
