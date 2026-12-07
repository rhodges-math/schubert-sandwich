import SchubertSandwich.RelativizedClasses.IndexedParallel
import Complexitylib.Mathlib.NatBits
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Indexed specified-precision root approximation

The approximation precision is a parameter of the whole root list, so the index of one root
selects the same approximant in every bit query. Both coordinates are signed dyadics.
-/

namespace RelativizedClasses

open Complexity
open scoped BigOperators

/-- Dense integer coefficients together with the requested absolute precision. -/
structure RootApproximationData where
  /-- The exact degree of the nonzero polynomial. -/
  degree : ℕ
  /-- The available number of magnitude bits per coefficient. -/
  coefficientBits : ℕ
  /-- The requested error is at most two to the negative of this integer. -/
  precision : ℕ
  /-- The coefficients are indexed by degree, starting at the constant coefficient. -/
  coefficient : Fin (degree + 1) → ℤ
  /-- All coefficient magnitudes fit the specified width. -/
  coefficient_fits : ∀ i, (coefficient i).natAbs < 2 ^ coefficientBits
  /-- The specified degree is exact. -/
  leading_ne_zero : coefficient (Fin.last degree) ≠ 0

/-- The polynomial interpreted over the complex numbers, for listing roots with multiplicity. -/
noncomputable def RootApproximationData.polynomial (input : RootApproximationData) :
    Polynomial ℂ :=
  ∑ i : Fin (input.degree + 1), Polynomial.monomial i.val (input.coefficient i : ℂ)

/-- The three binary size and precision fields, in coefficient stream order. -/
def RootApproximationData.shape (input : RootApproximationData) : List Bool :=
  pair input.degree.bits
    (pair input.coefficientBits.bits input.precision.bits)

/-- The dense coefficient word, with sign and magnitude fields in increasing degree order. -/
def RootApproximationData.literals (input : RootApproximationData) : List Bool :=
  (List.ofFn fun i => decide (input.coefficient i < 0) ::
    Nat.toBitsLE input.coefficientBits (input.coefficient i).natAbs).flatten

/-- The precision and coefficient bound fix the magnitude width of approximation numerators. -/
def RootApproximationData.numeratorBits (input : RootApproximationData) : ℕ :=
  input.coefficientBits + input.precision + 5

/-- Integer numerators of the real and imaginary parts, using one shared dyadic denominator. -/
abbrev ComplexDyadicNumerators := ℤ × ℤ

/-- Interpret the signed coordinates using two additional fractional bits. -/
noncomputable def ComplexDyadicNumerators.value (numerators : ComplexDyadicNumerators)
    (precision : ℕ) : ℂ :=
  ⟨(numerators.1 : ℝ) / (2 : ℝ) ^ (precision + 2),
    (numerators.2 : ℝ) / (2 : ℝ) ^ (precision + 2)⟩

/-- The selected coordinate, with false selecting the real part. -/
def ComplexDyadicNumerators.coordinate (numerators : ComplexDyadicNumerators) (imag : Bool) : ℤ :=
  if imag then numerators.2 else numerators.1

/-- A coordinate bit, starting with the sign followed by magnitude bits in little-endian order. -/
def ComplexDyadicNumerators.bit (numerators : ComplexDyadicNumerators) (imag : Bool) : ℕ → Bool
  | 0 => decide (numerators.coordinate imag < 0)
  | i + 1 => (numerators.coordinate imag).natAbs.testBit i

/-- The packed index of one signed coordinate bit of one approximate root. -/
def RootApproximationData.bitIndex (input : RootApproximationData) (root : Fin input.degree)
    (imag : Bool) (bit : Fin (input.numeratorBits + 1)) : ℕ :=
  (2 * root.val + imag.toNat) * (input.numeratorBits + 1) + bit.val

/-- The logarithmic parameter size that controls indexed workspace. -/
def RootApproximationData.parameterSize (input : RootApproximationData) : ℕ :=
  1 + input.degree.size + input.coefficientBits.size + input.precision.size

/-- One uniformly readable approximation list for all the roots at each specified precision. -/
def NeffIndexedRootApproximation : Prop :=
  ∃ (approx : (input : RootApproximationData) → Fin input.degree → ComplexDyadicNumerators)
    (k : ℕ) (machine : TM k) (constant power : ℕ), 0 < constant ∧
    ∀ input,
      (∃ roots : Fin input.degree → ℂ, (List.ofFn roots : Multiset ℂ) = input.polynomial.roots ∧
        ∀ i, ‖(approx input i).value input.precision - roots i‖ ≤
          (1 : ℝ) / (2 : ℝ) ^ input.precision) ∧
      (∀ i imag, ((approx input i).coordinate imag).natAbs < 2 ^ input.numeratorBits) ∧
      ∀ (i : Fin input.degree) (imag : Bool) (bit : Fin (input.numeratorBits + 1)),
        DecidesBitWithin machine
          (indexedReadRequest input.shape (input.bitIndex i imag bit) input.literals)
          ((approx input i).bit imag bit.val) (constant * input.parameterSize ^ power)

end RelativizedClasses
