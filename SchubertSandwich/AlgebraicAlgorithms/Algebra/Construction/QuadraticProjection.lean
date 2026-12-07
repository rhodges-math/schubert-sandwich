import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Additive projections for rational and modular Gaussian arithmetic -/

namespace PolynomialSystems.QuadraticComponents

open scoped BigOperators Polynomial

/-- Either component projection is additive. -/
def component {R : Type*} [AddMonoid R] {a b : R} (imag : Bool) :
    QuadraticAlgebra R a b →+ R where
  toFun z := if imag then z.im else z.re
  map_zero' := by cases imag <;> rfl
  map_add' z w := by cases imag <;> rfl

/-- A false component tag selects the real coordinate. -/
@[simp] theorem component_false {R : Type*} [AddMonoid R] {a b : R}
    (z : QuadraticAlgebra R a b) : component false z = z.re := rfl

/-- A true component tag selects the second coordinate. -/
@[simp] theorem component_true {R : Type*} [AddMonoid R] {a b : R}
    (z : QuadraticAlgebra R a b) : component true z = z.im := rfl

/-- The real component commutes with finite sum. -/
theorem re_finsetSum {R ι : Type*} [AddCommMonoid R] {a b : R}
    (s : Finset ι) (f : ι → QuadraticAlgebra R a b) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (component false) f s

/-- The imaginary component commutes with finite sum. -/
theorem im_finsetSum {R ι : Type*} [AddCommMonoid R] {a b : R}
    (s : Finset ι) (f : ι → QuadraticAlgebra R a b) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum (component true) f s

/-- Extract one component from every polynomial coefficient. -/
noncomputable def componentPolynomial {R : Type*} [CommSemiring R] {a b : R}
    (imag : Bool) (p : (QuadraticAlgebra R a b)[X]) : R[X] :=
  ∑ i ∈ p.support, Polynomial.monomial i (component imag (p.coeff i))

/-- The projection commutes with reading a coefficient, including outside support. -/
@[simp] theorem coeff_componentPolynomial {R : Type*} [CommSemiring R] {a b : R}
    (imag : Bool) (p : (QuadraticAlgebra R a b)[X]) (i : ℕ) :
    (componentPolynomial imag p).coeff i = component imag (p.coeff i) := by
  classical
  simp only [componentPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    exact ite_eq_right h
  · intro h
    rw [Polynomial.notMem_support_iff.mp h, map_zero, ite_eq_left rfl]

/-- The real part of a Gaussian polynomial product uses two convolutions. -/
theorem coeff_gaussianProduct_real {R : Type*} [CommRing R]
    (p q : (QuadraticAlgebra R (-1) 0)[X]) (i : ℕ) :
    ((p * q).coeff i).re =
      (componentPolynomial false p * componentPolynomial false q -
        componentPolynomial true p * componentPolynomial true q).coeff i := by
  rw [Polynomial.coeff_mul, re_finsetSum, Polynomial.coeff_sub, Polynomial.coeff_mul,
    Polynomial.coeff_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [sub_eq_add_neg]

/-- The imaginary part of a Gaussian polynomial product uses the crossed convolutions. -/
theorem coeff_gaussianProduct_imag {R : Type*} [CommRing R]
    (p q : (QuadraticAlgebra R (-1) 0)[X]) (i : ℕ) :
    ((p * q).coeff i).im =
      (componentPolynomial false p * componentPolynomial true q +
        componentPolynomial true p * componentPolynomial false q).coeff i := by
  rw [Polynomial.coeff_mul, im_finsetSum, Polynomial.coeff_add, Polynomial.coeff_mul,
    Polynomial.coeff_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [add_comm]

end PolynomialSystems.QuadraticComponents
