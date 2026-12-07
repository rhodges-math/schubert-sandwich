import SchubertSandwich.PolynomialSystems.Elimination.UnivariateSignCells
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.CompressedSignTable

/-! # Exact lookup of test signs at a root specified by its derivatives -/

namespace PolynomialSystems

open Polynomial RealAlgebraicSets

variable {ι : Type*} [Fintype ι]

/-- The name of a root uses the signs of the derivatives through the degree cap. -/
noncomputable def rootThomCode (p : Polynomial ℝ) (D : ℕ) (x : ℝ) (j : Fin (D + 1)) : SignType :=
  SignType.sign ((derivative^[j.val]) p |>.eval x)

/-- The signs of the derivatives through order `D` identify a real root of a nonzero polynomial of
degree at most `D`. -/
theorem rootThomCode_eq_iff {p : Polynomial ℝ} (hp : p ≠ 0) {D : ℕ} (hD : p.natDegree ≤ D)
    {x y : ℝ} (hx : p.IsRoot x) (hy : p.IsRoot y) : rootThomCode p D x = rootThomCode p D y ↔ x
      = y := by
  refine ⟨fun h => ?_, fun h => congrArg (rootThomCode p D) h⟩
  apply eq_of_roots_with_same_thom_signs p hp hx hy
  intro j
  exact (sign_eq_iff_sameSign _ _).mp (congrFun h (Fin.castLE (Nat.add_le_add_right hD 1) j))

end PolynomialSystems
