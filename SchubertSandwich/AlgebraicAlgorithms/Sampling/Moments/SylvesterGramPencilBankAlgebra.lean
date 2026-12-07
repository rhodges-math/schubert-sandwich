import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Polynomial.PencilDegree
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Convolution
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.TruncatedPolynomialPower
import Mathlib.Algebra.Polynomial.Expand

/-! # The two operands of the flattened characteristic pencil -/

namespace PolynomialSystems

open MvPolynomial
open scoped Polynomial

/-- Inserting a first variable shifts each original radix exponent by one place. -/
theorem radixPolynomial_rename_succ {b : ℕ} (base : ℕ)
    (p : MvPolynomial (Fin b) ℤ) :
    radixPolynomial base (rename Fin.succ p) =
      Polynomial.expand ℤ base (radixPolynomial base p) := by
  let shiftNames := rename (R := ℤ) (Fin.succ : Fin b → Fin (b + 1))
  have h : (radixPolynomial base).comp shiftNames.toRingHom =
      (Polynomial.expand ℤ base).toRingHom.comp (radixPolynomial base) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change radixPolynomial base (rename Fin.succ (C r : MvPolynomial (Fin b) ℤ)) =
        Polynomial.expand ℤ base (radixPolynomial base (C r))
      simp [radixPolynomial]
    · intro i
      change radixPolynomial base (rename Fin.succ (X i : MvPolynomial (Fin b) ℤ)) =
        Polynomial.expand ℤ base (radixPolynomial base (X i))
      simp only [rename_X, radixPolynomial, eval₂Hom_X', Fin.val_succ, map_pow, Polynomial.expand_X]
      rw [← pow_mul, Nat.mul_comm base, ← pow_succ]
  exact DFunLike.congr_fun h p

/-- Radix coding moves all entries to characteristic degree zero and leaves the
new variable in the degree-one slot. -/
theorem radixPolynomial_flattenedCharPencil {b n : ℕ} (base : ℕ)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ)) (i j : Fin n) :
    radixPolynomial base (flattenedCharPencil A i j) =
      (if i = j then Polynomial.X else 0) -
        Polynomial.expand ℤ base (radixPolynomial base (A i j)) := by
  rw [flattenedCharPencil_apply, map_sub, radixPolynomial_rename_succ]
  congr 1
  by_cases h : i = j
  · simp [h, radixPolynomial]
  · simp [h]

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Only diagonal positions contain the characteristic variable. -/
noncomputable def gramPencilDiagonal {q n : ℕ} (i j : Fin n) : (Word q)[X] :=
  if i = j then Polynomial.X else 0

/-- Insert a zero least significant exponent into every term of an entry. -/
noncomputable def gramPencilShift (q base : ℕ) {b : ℕ} (p : MvPolynomial (Fin b) ℤ) :
    (Word q)[X] :=
  (Polynomial.expand ℤ base (radixPolynomial base p)).map (Int.castRingHom (Word q))

/-- The leading variable and shifted entry are the two subtraction operands. -/
theorem gramPencil_sub {q b n : ℕ} (base : ℕ)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ)) (i j : Fin n) :
    radixWordPolynomial (q := q) base (flattenedCharPencil A i j) =
      gramPencilDiagonal i j - gramPencilShift q base (A i j) := by
  simp only [radixWordPolynomial, radixPolynomial_flattenedCharPencil, Polynomial.map_sub,
    gramPencilDiagonal, gramPencilShift]
  congr 1
  split <;> simp

/-- The positive operand has precisely one bit set on a diagonal entry. -/
theorem gramPencilDiagonal_bit {q n : ℕ} (i j : Fin n) (degree bit : Fin (2 ^ q)) :
    polynomialPrefixBits (gramPencilDiagonal i j) (polynomialPrefixAddress degree bit) =
      decide (i = j ∧ degree.val = 1 ∧ bit.val = 0) := by
  rw [polynomialPrefixBits_at, gramPencilDiagonal]
  by_cases hij : i = j
  · rw [ite_eq_left hij, Polynomial.coeff_X]
    by_cases hd : degree.val = 1
    · simp [hij, hd, modularBit_one]
    · simp [hij, hd, Ne.symm hd, modularBit]
  · simp [hij, modularBit]

/-- A zero least significant exponent reads the existing Gram coefficient. -/
theorem gramPencilShift_bit {q b base : ℕ} (hb : 0 < base) (p : MvPolynomial (Fin b) ℤ)
    (degree bit : Fin (2 ^ q)) :
    polynomialPrefixBits (gramPencilShift q base p) (polynomialPrefixAddress degree bit) =
      if degree.val % base = 0 then
        modularBit ((radixPolynomial base p).coeff (degree.val / base) : Word q) bit
      else false := by
  rw [polynomialPrefixBits_at, gramPencilShift, Polynomial.coeff_map, Polynomial.coeff_expand hb]
  by_cases h : degree.val % base = 0
  · have hdiv : base ∣ degree.val := Nat.dvd_of_mod_eq_zero h
    simp [h, hdiv]
  · have hdiv : ¬ base ∣ degree.val := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
    simp [h, hdiv, modularBit]

end RelativizedClasses
