import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.SignMoments

/-! # Combining two sign-count systems

The pair of existing atoms labels a candidate atom for the union. Its
size is the size of the intersection, which can be zero. A pair of rows
labels the product query, whose value is the sum of the products of the
two characters at each root.
-/

namespace PolynomialSystems

open Matrix
open scoped Kronecker

variable {X P Q I J : Type*} [Fintype X] [Fintype P] [Fintype Q]

/-- The sample count in each atom of a finite classification. -/
noncomputable def atomCount {A : Type*} (label : X → A) (a : A) : ℚ := by
  classical
  exact ((Finset.univ.filter fun x => label x = a).card : ℚ)

/-- The mass of an atom is the number of sample points assigned to it. -/
theorem matrix_mulVec_atomCount {A R : Type*} [Fintype A]
    (M : Matrix R A ℚ) (label : X → A) (i : R) :
    (M.mulVec (atomCount label)) i = ∑ x : X, M i (label x) := by
  classical
  change (∑ a : A, M i a * ((Finset.univ.filter fun x => label x = a).card : ℚ)) = _
  simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, mul_one]
  exact Finset.sum_fiberwise' _ label (M i)

/-- The tensor system is invertible if each starting sign-query system is. -/
theorem isUnit_kronecker_of_isUnit [DecidableEq P] [DecidableEq Q]
    (L : Matrix P P ℚ) (R : Matrix Q Q ℚ) (hL : IsUnit L) (hR : IsUnit R) :
    IsUnit (L ⊗ₖ R) := by
  obtain ⟨L, rfl⟩ := hL
  obtain ⟨R, rfl⟩ := hR
  exact ⟨{
    val := (L : Matrix P P ℚ) ⊗ₖ (R : Matrix Q Q ℚ)
    inv := (↑L⁻¹ : Matrix P P ℚ) ⊗ₖ (↑R⁻¹ : Matrix Q Q ℚ)
    val_inv := by simp only [← mul_kronecker_mul, Units.mul_inv, one_kronecker_one]
    inv_val := by simp only [← mul_kronecker_mul, Units.inv_mul, one_kronecker_one]
  }, rfl⟩

end PolynomialSystems
