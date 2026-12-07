import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Frame
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.DetSquarefreePart

/-! # Triangular polynomial division with an explicit common denominator -/

namespace PolynomialSystems

open Polynomial Matrix
open scoped Polynomial Matrix BigOperators

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The triangular quotient frame has one row for each candidate quotient coefficient. -/
noncomputable def symbolicSturmQuotientMatrix (q : R[X]) (n width : ℕ) :
    Matrix (Fin width) (Fin width) R :=
  Matrix.of fun i j => if j.val ≤ n + i.val then q.coeff (n + i.val - j.val) else 0

/-- Mapping the coefficients by a ring homomorphism commutes with constructing the symbolic quotient
matrix. -/
theorem map_symbolicSturmQuotientMatrix (f : R →+* S) (q : R[X]) (n width : ℕ) :
    (symbolicSturmQuotientMatrix q n width).map f = symbolicSturmQuotientMatrix (q.map f) n
      width := by
  ext i j
  simp only [symbolicSturmQuotientMatrix, Matrix.of_apply, Matrix.map_apply, Polynomial.coeff_map]
  split <;> simp only [map_zero]

/-- The common denominator is a power of the coefficient at the tagged divisor degree. -/
def symbolicSturmDivisor (q : R[X]) (m n : ℕ) : R := (q.coeff n) ^ (m - n + 1)

/-- The Cramer determinants yield the quotient multiplied by the common denominator. -/
noncomputable def symbolicSturmQuotient (p q : R[X]) (m n : ℕ) : R[X] :=
  let A := symbolicSturmQuotientMatrix q n (m - n + 1)
  let b := fun i : Fin (m - n + 1) => p.coeff (n + i.val)
  ∑ j : Fin (m - n + 1), monomial j.val (A.cramer b j)

/-- Mapping by a ring homomorphism commutes with computing the symbolic Sturm divisor. -/
theorem map_symbolicSturmDivisor (f : R →+* S) (q : R[X]) (m n : ℕ) :
    f (symbolicSturmDivisor q m n) = symbolicSturmDivisor (q.map f) m n := by
  simp only [symbolicSturmDivisor, map_pow, Polynomial.coeff_map]

/-- Mapping coefficients by a ring homomorphism commutes with computing the symbolic Sturm
quotient. -/
theorem map_symbolicSturmQuotient (f : R →+* S) (p q : R[X]) (m n : ℕ) :
    (symbolicSturmQuotient p q m n).map f = symbolicSturmQuotient (p.map f) (q.map f) m n := by
  simp only [symbolicSturmQuotient, Polynomial.map_sum, map_monomial, map_symbolicCramer,
    map_symbolicSturmQuotientMatrix, Polynomial.coeff_map, Function.comp_def]

variable {K : Type*} [Field K]

/-- Instantiating the divisor degree with the specialized degree recovers the triangular system. -/
theorem symbolicSturmQuotientMatrix_eq (q : K[X]) (width : ℕ) :
    symbolicSturmQuotientMatrix q q.natDegree width = polynomialQuotientMatrix q width := by
  ext i j
  rw [polynomialQuotientMatrix_apply]
  rfl

/-- The quotient is represented by a polynomial and one shared nonzero scalar denominator. -/
theorem symbolicSturmQuotient_eq {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hle : q.natDegree ≤ p.natDegree) :
    symbolicSturmQuotient p q p.natDegree q.natDegree =
      C (symbolicSturmDivisor q p.natDegree q.natDegree) * (p / q) := by
  let A := polynomialQuotientMatrix q (polynomialQuotientWidth p q)
  let b : Fin (polynomialQuotientWidth p q) → K := fun i => p.coeff (q.natDegree + i.val)
  have hd : symbolicSturmDivisor q p.natDegree q.natDegree = A.det := by
    rw [symbolicSturmDivisor, coeff_natDegree]
    exact (polynomialQuotientMatrix_det q _).symm
  have hA : A.det ≠ 0 := by
    rw [← hd, symbolicSturmDivisor, coeff_natDegree]
    exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq)
  rw [hd, ← determinantPolynomialQuotient_eq hp hq hle]
  simp only [symbolicSturmQuotient, symbolicSturmQuotientMatrix_eq, determinantPolynomialQuotient]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change monomial i.val (A.cramer b i) = C A.det * monomial i.val ((A.det⁻¹ • A.cramer b) i)
  rw [C_mul_monomial, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]

/-- Use the triangular computation to clear the denominator of a remainder. -/
noncomputable def symbolicSturmRemainder (p q : R[X]) (m n : ℕ) : R[X] :=
  C (symbolicSturmDivisor q m n) * p - symbolicSturmQuotient p q m n * q

/-- Mapping coefficients by a ring homomorphism commutes with computing the symbolic Sturm
remainder. -/
theorem map_symbolicSturmRemainder (f : R →+* S) (p q : R[X]) (m n : ℕ) :
    (symbolicSturmRemainder p q m n).map f = symbolicSturmRemainder (p.map f) (q.map f) m n := by
  rw [symbolicSturmRemainder, Polynomial.map_sub, Polynomial.map_mul, map_C,
    map_symbolicSturmDivisor, Polynomial.map_mul, map_symbolicSturmQuotient, symbolicSturmRemainder]

/-- For a valid division the displayed integer polynomial is the scaled remainder. -/
theorem symbolicSturmRemainder_eq {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hle : q.natDegree ≤ p.natDegree) :
    symbolicSturmRemainder p q p.natDegree q.natDegree =
      C (symbolicSturmDivisor q p.natDegree q.natDegree) * (p % q) := by
  rw [symbolicSturmRemainder, symbolicSturmQuotient_eq hp hq hle, mul_assoc, ← mul_sub,
    mul_comm (p / q), ← EuclideanDomain.mod_eq_sub_mul_div]

end PolynomialSystems
