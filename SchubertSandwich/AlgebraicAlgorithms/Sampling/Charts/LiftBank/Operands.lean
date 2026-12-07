import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.LiftBank.Core
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.LiftBank.Polynomial
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerLayout

/-! # Word operands of a lifted polynomial coefficient -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The scalar readout of a packed coefficient bank at exponent and bit addresses. -/
def SamplingLiftCoefficientReader {m : ℕ} (q : ℕ) (read : ℕ → Bool)
    (p : Fin m → Polynomial ℤ) : Prop :=
  ∀ (a : Fin m) (j i : Fin (2 ^ q)),
    read (a.val * (2 ^ q * 2 ^ q) + (j.val * 2 ^ q + i.val)) =
      modularBit ((p a).coeff j.val : Word q) i

private def rowUnsignedCoeff {m : ℕ} (radix : ℕ) (p : Fin m → Polynomial ℤ)
    (t : Option (LiftedSignTest (Fin m))) (k : ℕ) : ℤ :=
  t.elim 0 fun test => samplingLiftUnsignedCoeff radix p test.1 k

private theorem bit_zero {q : ℕ} (b : Fin (2 ^ q)) : modularBit (0 : Word q) b = false := by
  simp [modularBit]

private theorem bit_negOne {q : ℕ} (b : Fin (2 ^ q)) : modularBit (-1 : Word q) b = true := by
  have h : modularBit (-(0 : Word q) - 1) b = !(modularBit (0 : Word q) b) :=
    modularBit_complement 0 b
  simpa only [neg_zero, zero_sub, bit_zero, Bool.not_false] using h

private theorem samplingLiftRawGate_eval {q m : ℕ} (radix : ℕ)
    (p : Fin m → Polynomial ℤ) (t : Option (LiftedSignTest (Fin m)))
    (read : ℕ → Bool) (hread : SamplingLiftCoefficientReader q read p) (k b : Fin (2 ^ q)) :
    (samplingLiftRawGate q radix (samplingRowFields t) k.val b.val).eval read =
      modularBit (rowUnsignedCoeff radix p t k.val : Word q) b := by
  let j : Fin (2 ^ q) := ⟨k.val / radix, (Nat.div_le_self _ _).trans_lt k.isLt⟩
  have hcopy (a : Fin m) := hread a j b
  rcases t with _ | ⟨_ | ⟨kind, a⟩, sign⟩
  · simp [samplingLiftRawGate, samplingRowFields, rowUnsignedCoeff, AddressedGate.eval, bit_zero]
  · by_cases h₀ : k = 0
    · simp [samplingLiftRawGate, samplingRowFields, rowUnsignedCoeff, samplingLiftUnsignedCoeff,
        h₀, AddressedGate.eval, bit_negOne]
    · by_cases h₁ : k.val = 1
      · simp [samplingLiftRawGate, samplingRowFields, rowUnsignedCoeff, samplingLiftUnsignedCoeff,
          h₁, AddressedGate.eval, modularBit_one]
      · simp [samplingLiftRawGate, samplingRowFields, rowUnsignedCoeff, samplingLiftUnsignedCoeff,
          h₀, h₁, AddressedGate.eval, bit_zero]
  · by_cases h₀ : kind = 0
    · subst kind
      by_cases hk : k.val % radix = 0
      · simpa [samplingLiftRawGate, samplingRowFields, rowUnsignedCoeff, samplingLiftUnsignedCoeff,
          hk, AddressedGate.eval, j] using hcopy a
      · simp [samplingLiftRawGate, samplingRowFields, rowUnsignedCoeff, samplingLiftUnsignedCoeff,
          hk, AddressedGate.eval, bit_zero]
    · by_cases hk : k.val % radix = 1
      · simpa [samplingLiftRawGate, samplingRowFields, rowUnsignedCoeff, samplingLiftUnsignedCoeff,
          h₀, hk, AddressedGate.eval, j] using hcopy a
      · by_cases hz : k = 0
        · subst k
          by_cases h₁ : kind.val = 1
          · simp [samplingLiftRawGate, samplingRowFields, rowUnsignedCoeff,
              samplingLiftUnsignedCoeff, h₀, h₁, AddressedGate.eval, bit_negOne]
          · simp [samplingLiftRawGate, samplingRowFields, rowUnsignedCoeff,
              samplingLiftUnsignedCoeff, h₀, h₁, AddressedGate.eval, modularBit_one]
        · simp [samplingLiftRawGate, samplingRowFields, rowUnsignedCoeff, samplingLiftUnsignedCoeff,
            h₀, hk, hz, AddressedGate.eval, bit_zero]

/-- One independent word subtraction reads the raw coefficient and zero in sign order. -/
def samplingLiftOperandBits {m : ℕ} (q radix : ℕ) (p : Fin m → Polynomial ℤ)
    (t : Option (LiftedSignTest (Fin m))) (k : Fin (2 ^ q)) :
    Fin (wordSubtractSchedule q).literalCount → Bool :=
  let w : Word q := rowUnsignedCoeff radix p t k.val
  if (samplingRowFields t).lift = 0 then carryInputs (modularBit w) (modularBit 0)
  else carryInputs (modularBit 0) (modularBit w)

/-- The operand gate reads the word selected by the lifted sign test and its bit address. -/
theorem samplingLiftOperandGate_eval {q m : ℕ} (radix : ℕ)
    (p : Fin m → Polynomial ℤ) (t : Option (LiftedSignTest (Fin m))) (read : ℕ → Bool)
    (hread : SamplingLiftCoefficientReader q read p) (k : Fin (2 ^ q))
    (b : Fin (wordSubtractSchedule q).literalCount) :
    (samplingLiftOperandGate q radix (samplingRowFields t) k.val b.val).eval read =
      samplingLiftOperandBits q radix p t k b := by
  let f := samplingRowFields t
  have hb : b.val < 2 * 2 ^ q := b.isLt
  unfold samplingLiftOperandGate samplingLiftOperandBits carryInputs
  dsimp only
  by_cases hl : b.val < 2 ^ q
  · by_cases hs : f.lift = 0
    · rw [ite_eq_left hl, ite_eq_left hs, ite_eq_left hs, dite_eq_left hl]
      exact samplingLiftRawGate_eval radix p t read hread k ⟨b.val, hl⟩
    · simp only [hl, hs, f, ite_true, ite_false, dite_true, AddressedGate.eval, modularBit,
        ZMod.val_zero, Nat.zero_testBit]
  · have hi : b.val - 2 ^ q < 2 ^ q := by omega
    by_cases hs : f.lift = 0
    · simp only [hl, hs, f, hb, ite_true, ite_false, dite_false, AddressedGate.eval, modularBit,
        ZMod.val_zero, Nat.zero_testBit]
    · rw [ite_eq_right hl, ite_eq_left hb, ite_eq_right hs, ite_eq_right hs, dite_eq_right hl]
      exact samplingLiftRawGate_eval radix p t read hread k ⟨b.val - 2 ^ q, hi⟩

/-- The subtraction output is the coefficient of the signed lift polynomial. -/
theorem samplingLiftWord_eval {q m radix : ℕ} (hr : 1 < radix) (p : Fin m → Polynomial ℤ)
    (t : Option (LiftedSignTest (Fin m))) (k b : Fin (2 ^ q)) :
    (wordSubtractSchedule q).circuit.eval (samplingLiftOperandBits q radix p t k) b =
      modularBit ((samplingLiftPolynomial radix p t).coeff k.val : Word q) b := by
  rcases t with _ | ⟨u, sign⟩
  · simp [samplingLiftOperandBits, samplingRowFields, rowUnsignedCoeff, wordSubtractSchedule_eval,
      samplingLiftPolynomial]
  · rcases u with _ | ⟨kind, atom⟩ <;> cases sign <;>
      simp [samplingLiftOperandBits, samplingRowFields, rowUnsignedCoeff, wordSubtractSchedule_eval,
        samplingLiftPolynomial, coeff_samplingLiftUnsigned hr]

end RelativizedClasses
