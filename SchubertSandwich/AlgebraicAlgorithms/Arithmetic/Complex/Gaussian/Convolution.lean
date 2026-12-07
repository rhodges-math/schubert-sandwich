import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.ConvolutionCombine
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.EncodedProduct

/-! # Truncated modular Gaussian convolution and its power bank -/

namespace RelativizedClasses

open Polynomial
open scoped Polynomial

/-- Gather the coefficient words into the real and imaginary component prefixes. -/
def gaussianConvolutionOutputRoute (q wire : ℕ) : AddressedGate :=
  .copy (wire / (2 ^ q) * (carryAdderSchedule q).width + wire % (2 ^ q))

/-- The complete modular Gaussian multiplication. -/
abbrev gaussianConvolution (q : ℕ) : LayerSchedule :=
  (gaussianCombineStage q).routeInto (bitSource (2 * (2 ^ q * 2 ^ q)))
    (gaussianConvolutionOutputRoute q)

/-- Truncated Gaussian multiplication has the encoded binary-operation interface. -/
theorem gaussianConvolution_eval {q : ℕ} (p r : GaussianModPolynomial q)
    (i : Fin (2 * (2 ^ q * 2 ^ q))) :
    (gaussianConvolution q).circuit.eval (carryInputs (gaussianPolynomialBits p)
      (gaussianPolynomialBits r)) i =
      gaussianPolynomialBits (p * r) i := by
  obtain ⟨b, j, hb⟩ := exists_block_address i
  obtain ⟨k, bit, hj⟩ := exists_block_address j
  let imag : Bool := decide (b.val = 1)
  have hIm : imag.toNat = b.val := by
    dsimp only [imag]
    by_cases h : b.val = 1
    · simp [h]
    · have h0 : b.val = 0 := by have hi := b.isLt; omega
      simp [h0]
  have haj : (polynomialPrefixAddress k bit).val = j.val := hj.symm
  have hae : imag.toNat * (2 ^ q * 2 ^ q) + (polynomialPrefixAddress k bit).val = i.val := by
    rw [hIm, haj, ← hb]
  have hI : i = ⟨imag.toNat * (2 ^ q * 2 ^ q) + (polynomialPrefixAddress k bit).val,
      hae.symm ▸ i.isLt⟩ :=
    Fin.ext hae.symm
  have hi : i.val = (imag.toNat * 2 ^ q + k.val) * 2 ^ q + bit.val := by
    rw [hb, hj, hIm]
    ring
  let block : Fin (2 * 2 ^ q) := ⟨imag.toNat * 2 ^ q + k.val, by
    have hk := k.isLt
    cases imag <;> simp <;> omega⟩
  have hsel : gaussianCombineImag q block.val = imag := by
    change decide (2 ^ q ≤ imag.toNat * 2 ^ q + k.val) = imag
    cases imag
    · simp only [Bool.toNat_false, zero_mul, zero_add, Nat.not_le_of_gt k.isLt, decide_false]
    · simp only [Bool.toNat_true, one_mul, Nat.le_add_right, decide_true]
  have hm : block.val % (2 ^ q) = k.val := by
    change (imag.toNat * 2 ^ q + k.val) % (2 ^ q) = _
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  have hdiv : i.val / (2 ^ q) = block.val := by rw [hi]; exact block_address_div block bit
  have hmod : i.val % (2 ^ q) = bit.val := by rw [hi]; exact block_address_mod block bit
  simp only [gaussianConvolutionOutputRoute, hdiv, hmod, AddressedGate.eval]
  change (gaussianCombineStage q).contents (carryInputs (gaussianPolynomialBits p)
    (gaussianPolynomialBits r))
    (gaussianCombineStage q).depth (block.val * (carryAdderSchedule q).width + bit.val) = _
  rw [gaussianCombineStage_contents]
  conv_rhs => rw [hI, gaussianPolynomialBits_at, polynomialPrefixBits_at]
  rw [hsel, hm, PolynomialSystems.QuadraticComponents.coeff_componentPolynomial]

end RelativizedClasses
