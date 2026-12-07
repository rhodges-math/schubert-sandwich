import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.QueryPolynomialMoments
import SchubertSandwich.PolynomialSystems.Elimination.MagnitudeMeasure

/-! # Integer matrices for the sign-count compression step -/

namespace PolynomialSystems

open Polynomial Matrix
open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Cramer compression uses integer matrix entries in the set of three signs. -/
def integerTernaryQueryMatrix {Row Col : Type*}
    (queries : Row → I → Fin 3) (patterns : Col → I → SignType) : Matrix Row Col ℤ :=
  Matrix.of fun i j => ∏ k, (signedInteger (patterns j k)) ^ (queries i k).val

/-- Casting the integer ternary query matrix to the rationals recovers the rational query matrix. -/
theorem map_integerTernaryQueryMatrix {Row Col : Type*}
    (q : Row → I → Fin 3) (p : Col → I → SignType) :
    (integerTernaryQueryMatrix q p).map (Int.castRingHom ℚ) = ternaryQueryMatrix q p := by
  ext i j
  simp only [Matrix.map_apply, integerTernaryQueryMatrix, ternaryQueryMatrix, ternaryCharacter,
    Matrix.of_apply, Int.coe_castRingHom, Int.cast_prod, Int.cast_pow]

private theorem ternaryProduct_natAbs_le (e : I → Fin 3) (s : I → SignType) :
    (∏ i, signedInteger (s i) ^ (e i).val : ℤ).natAbs ≤ 1 := by
  calc
    _ ≤ ∏ i, intMagnitudeMeasure.weight (signedInteger (s i) ^ (e i).val) :=
      intMagnitudeMeasure.weight_prod_le _ _
    _ ≤ ∏ _ : I, 1 := by
      apply Finset.prod_le_prod
      intro i _
      apply (intMagnitudeMeasure.weight_pow_le _ _).trans
      have h : intMagnitudeMeasure.weight (signedInteger (s i)) ≤ 1 := by
        cases s i <;> decide
      simpa only [one_pow] using Nat.pow_le_pow_left h (e i).val
    _ = 1 := Finset.prod_const_one

/-- Each integer ternary query entry has absolute value at most one. -/
theorem integerTernaryQueryMatrix_natAbs_le {Row Col : Type*}
    (q : Row → I → Fin 3) (p : Col → I → SignType) (i : Row) (j : Col) :
    (integerTernaryQueryMatrix q p i j).natAbs ≤ 1 :=
  ternaryProduct_natAbs_le (q i) (p j)

end PolynomialSystems
