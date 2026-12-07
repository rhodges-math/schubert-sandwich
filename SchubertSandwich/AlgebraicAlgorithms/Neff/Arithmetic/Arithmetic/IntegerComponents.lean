import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.HomogeneousCompose
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.MatrixWords

/-! # Integer components of an exact complex contour polynomial -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial Finset
open scoped Polynomial

/-- Each real component has the same integer coefficient register as the
corresponding part of the common-denominator complex numerator. -/
noncomputable def integerComponentNumerator (p : GaussianScaledPolynomial) (imag : Bool)
    (degree : ℕ) :
    ℤ[X] :=
  ∑ i ∈ Finset.range (degree + 1), monomial i (PolynomialSystems.QuadraticComponents.component imag
    (p.numerator.coeff i))

/-- Reading a component coefficient uses the same degree slot as the complex numerator. -/
theorem integerComponentNumerator_coeff {p : GaussianScaledPolynomial} {degree : ℕ}
    (hd : p.numerator.natDegree ≤ degree) (imag : Bool) (i : ℕ) :
    (p.integerComponentNumerator imag degree).coeff i
      = PolynomialSystems.QuadraticComponents.component imag (p.numerator.coeff i) := by
  classical
  simp only [integerComponentNumerator, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : i ≤ degree
  · simp only [Finset.mem_range, Nat.lt_succ_iff, h, ite_true]
  · simp only [Finset.mem_range, Nat.lt_succ_iff, h, ite_false,
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_of_not_ge h))]
    cases imag <;> simp [PolynomialSystems.QuadraticComponents.component]

/-- The integer component has no coefficient beyond the numerator's degree bound. -/
theorem integerComponentNumerator_natDegree_le {p : GaussianScaledPolynomial} {degree : ℕ}
    (hd : p.numerator.natDegree ≤ degree) (imag : Bool) :
    (p.integerComponentNumerator imag degree).natDegree ≤ degree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i hi
  rw [integerComponentNumerator_coeff hd, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]
  cases imag <;> simp [PolynomialSystems.QuadraticComponents.component]

/-- Both projected polynomials have the same positive rational scale. -/
theorem rationalComponentPolynomial_value {p : GaussianScaledPolynomial} {degree : ℕ}
    (hd : p.numerator.natDegree ≤ degree) (imag : Bool) :
    rationalComponentPolynomial p.value imag =
      C (1 / (p.denominator : ℚ)) * (p.integerComponentNumerator imag degree).map
        (Int.castRingHom ℚ) := by
  ext i
  rw [rationalComponentPolynomial_coeff, coeff_C_mul, coeff_map, integerComponentNumerator_coeff hd]
  rw [value, coeff_C_mul, coeff_map]
  cases imag <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    PolynomialSystems.QuadraticComponents.component_false,
      PolynomialSystems.QuadraticComponents.component_true, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, gaussianNumeratorEmbedding_re,
      gaussianNumeratorEmbedding_im, Int.coe_castRingHom, mul_zero, zero_mul, add_zero]

end PolynomialSystems.GaussianScaledPolynomial

namespace RelativizedClasses

open PolynomialSystems Polynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The two complex numerator planes already form the raw integer polynomial pair. -/
theorem gaussianPolynomialBits_integerComponents {q degree : ℕ} (p : GaussianScaledPolynomial)
    (hd : p.numerator.natDegree ≤ degree) :
    gaussianPolynomialBits (p.numerator.map (gaussianWordReduction q)) =
      remainderPairBits (p.integerComponentNumerator false degree) (p.integerComponentNumerator
        true degree) := by
  let P := p.numerator.map (gaussianWordReduction q)
  let R := p.integerComponentNumerator false degree
  let I := p.integerComponentNumerator true degree
  funext j
  obtain ⟨im, k, bit, h⟩ := exists_gaussianCoefficientAddress j
  have hj : j = ⟨gaussianCoefficientAddress q im k.val bit.val, gaussianCoefficientAddress_lt
    im k bit⟩ :=
    Fin.ext h
  rw [hj, gaussianPolynomialBits_component P im k bit]
  have hload := remainderFrameCoeff_read R I im k bit
  let w : Fin (gaussianCoefficientCapacity q) :=
    ⟨gaussianCoefficientAddress q im k.val bit.val, gaussianCoefficientAddress_lt im k bit⟩
  have addr : w.val = im.toNat * (2 ^ q * 2 ^ q) + (k.val * 2 ^ q + bit.val) := rfl
  rw [← addr] at hload
  have read := (bitSource_contents (remainderPairBits (q := q) R I) w).symm.trans hload
  change modularBit (PolynomialSystems.QuadraticComponents.component im (P.coeff k.val)) bit
    = remainderPairBits R I w
  rw [read, coeff_map]
  cases im
  · rw [PolynomialSystems.QuadraticComponents.component_false, gaussianWordReduction_re]
    change modularBit ((p.numerator.coeff k.val).re : Word q) bit = modularBit (R.coeff k.val
      : Word q) bit
    rw [GaussianScaledPolynomial.integerComponentNumerator_coeff hd,
      PolynomialSystems.QuadraticComponents.component_false]
  · rw [PolynomialSystems.QuadraticComponents.component_true, gaussianWordReduction_im]
    change modularBit ((p.numerator.coeff k.val).im : Word q) bit = modularBit (I.coeff k.val
      : Word q) bit
    rw [GaussianScaledPolynomial.integerComponentNumerator_coeff hd,
      PolynomialSystems.QuadraticComponents.component_true]

end RelativizedClasses