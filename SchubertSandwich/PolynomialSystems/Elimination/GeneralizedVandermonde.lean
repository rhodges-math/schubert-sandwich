import SchubertSandwich.PolynomialSystems.Elimination.PowerPolynomials
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Nonsingularity of power matrices at distinct positive arguments -/

namespace PolynomialSystems

open Polynomial Matrix
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- A square power matrix with distinct positive real rows and distinct natural
exponents has nonzero complex determinant. -/
theorem det_powerMatrix_ne_zero (points : ι → ℝ) (exponents : ι → ℕ)
    (hpositive : ∀ i, 0 < points i) (hinj : Function.Injective points)
    (hexps : Function.Injective exponents) :
    (Matrix.of (fun i j => (points i : ℂ) ^ exponents j)).det ≠ 0 := by
  classical
  let M := Matrix.of (fun i j => (points i : ℂ) ^ exponents j)
  intro hM
  obtain ⟨c, hc, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (show M.det = 0 from hM)
  have h (i : ι) : (∑ j, c j * (points i : ℂ) ^ exponents j) = 0 := by
    have hi : (∑ j, (points i : ℂ) ^ exponents j * c j) = 0 := congrFun hker i
    simpa only [mul_comm] using hi
  exact (not_lt_of_ge (Finset.card_le_univ _))
    (card_lt_nonzero_of_power_equations points hpositive hinj exponents hexps c hc h)

end PolynomialSystems
