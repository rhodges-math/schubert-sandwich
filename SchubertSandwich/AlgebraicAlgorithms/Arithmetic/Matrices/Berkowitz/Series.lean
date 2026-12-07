import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Formal power series and the characteristic pencil -/

noncomputable section

namespace PolynomialSystems.Berkowitz

open Matrix
open scoped BigOperators PowerSeries Polynomial

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The formal characteristic pencil has constant coefficient equal to the identity. -/
def pencil (M : Matrix ι ι R) : Matrix ι ι R⟦X⟧ :=
  1 - (PowerSeries.X : R⟦X⟧) • M.map PowerSeries.C

/-- The inverse characteristic pencil is the entrywise generating series of matrix powers. -/
def geometricInverse (M : Matrix ι ι R) : Matrix ι ι R⟦X⟧ :=
  fun i j => PowerSeries.mk fun k => (M ^ k) i j

/-- Multiplication by the formal variable shifts a coefficient by one place. -/
theorem coeff_X_mul_succ (φ : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff (k + 1) (PowerSeries.X * φ) = PowerSeries.coeff k φ := by
  simpa only [pow_one, Nat.add_comm] using PowerSeries.coeff_X_pow_mul φ 1 k

/-- Multiplication by the formal variable annihilates the constant coefficient. -/
theorem coeff_X_mul_zero (φ : R⟦X⟧) :
    PowerSeries.coeff 0 (PowerSeries.X * φ) = 0 := by
  simp

private theorem coeff_geometricInverse_mul (M : Matrix ι ι R) (i j : ι) (k : ℕ) :
    PowerSeries.coeff k ((geometricInverse M * M.map PowerSeries.C) i j) =
      (M ^ (k + 1)) i j := by
  rw [Matrix.mul_apply, map_sum, pow_succ, Matrix.mul_apply]
  simp only [Matrix.map_apply, PowerSeries.coeff_mul_C, geometricInverse, PowerSeries.coeff_mk]

/-- The generating series is a left inverse of the characteristic pencil. -/
theorem geometricInverse_mul_pencil (M : Matrix ι ι R) :
    geometricInverse M * pencil M = 1 := by
  rw [pencil, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, sub_eq_iff_eq_add]
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro k
  simp only [geometricInverse, PowerSeries.coeff_mk, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, map_add]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, add_zero, pow_zero]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | succ k =>
    rw [coeff_X_mul_succ, coeff_geometricInverse_mul]
    have h : PowerSeries.coeff (k + 1) ((1 : Matrix ι ι R⟦X⟧) i j) = 0 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h, zero_add]

/-- The formal pencil determinant is the series of the reverse characteristic polynomial. -/
theorem det_pencil (M : Matrix ι ι R) : (pencil M).det = (M.charpolyRev : R⟦X⟧) := by
  let h : R[X] →+* R⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  change (pencil M).det = h M.charpolyRev
  rw [Matrix.charpolyRev, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.smul_apply,
    smul_eq_mul, map_mul]
  have h1 : h ((1 : Matrix ι ι R[X]) i j) = (1 : Matrix ι ι R⟦X⟧) i j := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h1]
  simp only [pencil, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    h, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C]

variable {η : Type*} [Fintype η] [DecidableEq η]

/-- Clearing the upper-right block needs only a left inverse of the lower-right block. -/
theorem det_fromBlocks_of_leftInverse (A : Matrix η η R) (B : Matrix η ι R)
    (C : Matrix ι η R) (D G : Matrix ι ι R) (h : G * D = 1) :
    (Matrix.fromBlocks A B C D).det = (A - B * G * C).det * D.det := by
  let E : Matrix (η ⊕ ι) (η ⊕ ι) R := Matrix.fromBlocks 1 (-(B * G)) 0 1
  have hE : E.det = 1 := by
    simp only [E, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have he : E * Matrix.fromBlocks A B C D =
      Matrix.fromBlocks (A - B * G * C) 0 C D := by
    simp only [E, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, zero_add,
      Matrix.neg_mul, ← sub_eq_add_neg]
    rw [Matrix.mul_assoc B G D, h, Matrix.mul_one, sub_self]
  have hh := congrArg Matrix.det he
  rw [Matrix.det_mul, hE, one_mul, Matrix.det_fromBlocks_zero₁₂] at hh
  exact hh

end PolynomialSystems.Berkowitz
