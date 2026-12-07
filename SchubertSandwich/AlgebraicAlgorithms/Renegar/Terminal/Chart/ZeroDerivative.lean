import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.Semantics
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Core

/-! # Read original signs from the derivative chart -/

namespace PolynomialSystems

open Polynomial MvPolynomial

/-- The zero-order test is the first entry in each block of derivative orders. -/
def freeChartZeroDerivativeIndex {m : ℕ} (D : ℕ) (i : Fin m) : Fin (m * (D + 1)) :=
  ⟨i.val * (D + 1), Nat.mul_lt_mul_of_pos_right i.isLt (Nat.succ_pos D)⟩

/-- The zero-order entries in a chart's sign profile are the state's sign vector. -/
theorem BlockState.freeChartTests_zeroDerivativeSign (S : BlockState []) (D : ℕ)
    (z : Fin 1 → ℝ) (i : Fin S.tests) :
    SignType.sign (aeval z (S.freeChartTests D (freeChartZeroDerivativeIndex D i))) =
      S.signVector z i := by
  have hDerivative :
      S.freeProjectionDerivatives D (freeChartZeroDerivativeIndex D i) =
        freeCoordinatePolynomial (S.polynomial i) := by
    simp only [BlockState.freeProjectionDerivatives, indexedDerivativeTest,
      freeChartZeroDerivativeIndex,
      Nat.mul_mod_left, Nat.mul_div_cancel _ (Nat.succ_pos D), Function.iterate_zero_apply]
  have hCoord : (fun _ : Fin 1 => z 0) = z :=
    funext fun j => congrArg z (Subsingleton.elim 0 j)
  let p : MvPolynomial (Fin 1) ℤ := S.polynomial i
  change _ = SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) z p)
  rw [S.freeChartTests_eval, hDerivative]
  exact congrArg SignType.sign ((eval₂_freeCoordinatePolynomial p (z 0)).trans
    (congrArg (fun point : Fin 1 → ℝ => MvPolynomial.eval₂ (Int.castRingHom ℝ) point p) hCoord))

end PolynomialSystems
