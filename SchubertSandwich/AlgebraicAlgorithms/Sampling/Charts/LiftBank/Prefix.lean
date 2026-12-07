import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.LiftBank.Correct
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.LiftBank.Radix
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.InitPolynomialPrefix
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.UnaryDepth
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Size

/-! # Lift-bank polynomial prefixes and their source in the initial Renegar bank -/

namespace PolynomialSystems

/-- The first occurrence contributes a lifted constraint; unused rows denote zero. -/
noncomputable def samplingLiftActivePolynomial {k m n d : ℕ}
    (g : Fin m → MvPolynomial (Fin k) ℤ) (s : SamplingShape m n d)
    (row : Fin (n + 1)) : MvPolynomial (Fin (k + 1)) ℤ := by
  classical
  exact if firstActiveRow s.rows row then (s.rows row).elim 0 (finiteLiftedSignTest g) else 0

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems

/-- The physical row prefix stores the lifted multivariate polynomial, or zero. -/
theorem samplingLiftBank_rowPrefix {source : LayerSchedule} {q k m n d radix : ℕ}
    (hr : 1 < radix) (input : Fin source.literalCount → Bool) (g : Fin m → MvPolynomial (Fin k) ℤ)
    (hread : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial radix (g i)))
    (s : SamplingShape m n d) (t : SamplingProjectionAddress m n d) (row : Fin (n + 1))
    (position : Fin (2 ^ q * 2 ^ q)) :
    let address := ((samplingProjectionOrdinal m n d).index (s, t)).val
    let bank := samplingLiftBank source q m n d radix address
    bank.contents input bank.depth (row.val * (2 ^ q * 2 ^ q) + position.val) =
      polynomialPrefixBits (radixWordPolynomial (q := q) radix (samplingLiftActivePolynomial
        g s row))
        position := by
  classical
  intro address bank
  obtain ⟨slot, bit, h⟩ := exists_block_address position
  have he : position = polynomialPrefixAddress slot bit := Fin.ext h
  subst position
  change bank.contents input bank.depth (row.val * (2 ^ q * 2 ^ q) + (slot.val * 2 ^ q +
    bit.val)) = _
  have hw : row.val * (2 ^ q * 2 ^ q) + (slot.val * 2 ^ q + bit.val) =
      (row.val * 2 ^ q + slot.val) * 2 ^ q + bit.val := by ring
  rw [hw, samplingLiftBank_read hr input (fun i => radixPolynomial radix (g i)) hread s t
    row slot bit,
    polynomialPrefixBits_at, Polynomial.coeff_map]
  by_cases hf : firstActiveRow s.rows row
  · have hf' := (samplingProjectionRowFresh_index s t row).mpr hf
    rw [ite_eq_left hf', samplingLiftActivePolynomial, ite_eq_left hf]
    cases s.rows row with
    | none => simp [samplingLiftPolynomial]
    | some u =>
      exact congrArg (fun p : Polynomial ℤ =>
        modularBit (p.coeff slot.val : ZMod (2 ^ (2 ^ q))) bit)
        (samplingLiftPolynomial_radix radix g u)
  · have hf' : ¬ samplingProjectionRowFresh m n d address row.val :=
      fun h => hf ((samplingProjectionRowFresh_index s t row).mp h)
    rw [ite_eq_right hf', samplingLiftActivePolynomial, ite_eq_right hf]
    simp [modularBit]

/-- The verified importer supplies a coefficient reader without an extra packing assumption. -/
theorem renegarInitSchedule_samplingLiftReader (formula : RealQEFormula)
    (degree width q radix : ℕ) (fits : formula.Fits degree width)
    (hr : 1 < radix) (hdegree : degree < radix) :
    let source := renegarInitSchedule (formula.shape degree width) q q radix
    let input := renegarLiteralBits formula degree width
    SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun a => radixPolynomial radix (formula.polynomial a)) := by
  intro source input atom u b
  have h := congrFun (renegarInitSchedule_atomPrefix formula degree width q radix fits hr
    hdegree atom)
    (polynomialPrefixAddress u b)
  rw [LayerSchedule.eval_eq_contents, polynomialPrefixBits_at, Polynomial.coeff_map] at h
  exact h

/-- The increment in depth is linear in the word exponent, and the number of
registers is bounded by the prior width or a fixed multiple of the row bank. -/
theorem samplingLiftBank_resource (source : LayerSchedule) (q m n d radix address : ℕ) :
    let bank := samplingLiftBank source q m n d radix address
    bank.depth = source.depth + (2 * q + 12) ∧
      bank.width ≤ max source.width ((n + 1) * 2 ^ (3 * q + 4)) := by
  intro bank
  obtain ⟨_, _, hd, hw⟩ := samplingLiftBank_size source q m n d radix address
  have coreWidth : (samplingLiftBankCore q n).width ≤ (n + 1) * 2 ^ (3 * q + 4) := by
    change ((n + 1) * 2 ^ q) * (wordSubtractSchedule q).width ≤ _
    refine (Nat.mul_le_mul_left _ (PolynomialSystems.Berkowitz.subtractWidth_le q)).trans ?_
    rw [Nat.mul_assoc, ← pow_add, show q + (2 * q + 4) = 3 * q + 4 by omega]
  have outWidth : ((n + 1) * 2 ^ q) * 2 ^ q ≤ (samplingLiftBankCore q n).width :=
    Nat.mul_le_mul_left _ (wordSubtractSchedule q).resultCount_le
  constructor
  · rw [hd, PolynomialSystems.Berkowitz.wordSubtractSchedule_depth]
    omega
  · rw [hw]
    exact max_le (max_le (le_max_left _ _) (coreWidth.trans (le_max_right _ _)))
      ((outWidth.trans coreWidth).trans (le_max_right _ _))

end RelativizedClasses
