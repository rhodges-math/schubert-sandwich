import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Projection.SignsRead
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Convolution
import SchubertSandwich.PolynomialSystems.Elimination.SamplingBaseSpecialization

/-! # Exact signed specialization at arity zero -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial

/-- Evaluation on the empty base preserves the signed integer coefficient. -/
theorem samplingBaseEval_finZero (base : Fin 0 → ℝ) (p : MvPolynomial (Fin 0) ℤ) :
    samplingBaseEval base p = (p.coeff 0 : ℝ) := by
  conv_lhs => rw [eq_C_of_isEmpty p]
  exact eval₂Hom_C _ _ _

/-- The radix word's constant coefficient is the integer constant reduced modulo the word. -/
theorem radixWordPolynomial_finZero_coeff {q : ℕ} (base : ℕ) (p : MvPolynomial (Fin 0) ℤ) :
    (radixWordPolynomial (q := q) base p).coeff 0 =
      (p.coeff 0 : ZMod (2 ^ (2 ^ q))) := by
  conv_lhs => rw [eq_C_of_isEmpty p]
  change ((radixPolynomial base (C (p.coeff 0))).map
    (Int.castRingHom (ZMod (2 ^ (2 ^ q))))).coeff 0 = _
  rw [radixPolynomial, eval₂Hom_C, Polynomial.coeff_map, Polynomial.coeff_C_zero,
    Int.coe_castRingHom]

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems

/-- Exact projection words over the empty base give a single canonical profile. -/
theorem qeFreeProjectionSignBank_reads_constant {source : LayerSchedule}
    {q tests offset sideBase extra base : ℕ}
    (input : Fin source.literalCount → Bool) (p : Fin tests → MvPolynomial (Fin 0) ℤ)
    (hFit : ∀ i, signedWordFits (2 ^ q) ((p i).coeff 0))
    (hSource : ∀ (i : Fin tests) (bit : Fin (2 ^ q * 2 ^ q)),
      source.contents input source.depth (offset + (i.val * (2 ^ q * 2 ^ q) + bit.val)) =
        polynomialPrefixBits (radixWordPolynomial base (p i)) bit)
    (point : Fin 0 → ℝ) (j : Fin (1 + 2 * tests)) :
    let S := qeFreeProjectionSignBank source q tests offset sideBase extra
    S.contents input S.depth j.val =
      qeRetainedRowBits (fun i => SignType.sign (samplingBaseEval point (p i))) j := by
  intro S
  have hSign (i : Fin tests) : SignType.sign (samplingBaseEval point (p i)) =
      SignType.sign ((p i).coeff 0) := by
    rw [samplingBaseEval_finZero, sign_intCast]
  simp_rw [hSign]
  apply qeFreeProjectionSignBank_reads (q := q) (offset := offset) (sideBase := sideBase)
    (extra := extra)
    input (fun i => (p i).coeff 0) hFit _ j
  intro i bit
  let zero : Fin (2 ^ q) := ⟨0, Nat.two_pow_pos q⟩
  let k := polynomialPrefixAddress zero bit
  have hbit : k.val = bit.val := by
    simp only [k, polynomialPrefixAddress, zero, Nat.zero_mul, Nat.zero_add]
  rw [← hbit, hSource i k, polynomialPrefixBits_at]
  change modularBit ((radixWordPolynomial base (p i)).coeff 0) bit = _
  rw [radixWordPolynomial_finZero_coeff]

end RelativizedClasses
