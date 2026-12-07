import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.Monomial
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.EquationCoeffs

/-! # The zero coefficients outside the active outer pencil positions -/

namespace PolynomialSystems

open MvPolynomial

variable {n b : ℕ}

private abbrev BasePolynomial (b : ℕ) := MvPolynomial (Fin b) ℤ

/-- Outside the two outer coefficients or the shifted spatial box, the equation coefficient is
zero. -/
theorem flatGradientCoefficient_eq_zero_of_guard {B outer inner : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial (BasePolynomial b)))
    (Q : MvPolynomial (Fin n) (BasePolynomial b)) (j : Fin n) (e : Fin n →₀ ℕ)
    (t : Option (Fin n) →₀ ℕ) (u : Fin b →₀ ℕ) (hp : p.totalDegree < B) (hQ : Q.totalDegree < B)
    (h : ¬(t = 0 ∧ outer < 2 ∧ e j + 1 < B)) :
    ((flatGradientEquations p Q j).coeff e).coeff (resultantFlatExponent t outer inner u) = 0 := by
  rw [flatGradientEquations_coeff_pencil]
  by_cases ht : t = 0
  · rw [ite_eq_left ht]
    by_cases hShift : e j + 1 < B
    · have hout : 2 ≤ outer := Nat.le_of_not_gt (fun ho => h ⟨ht, ho, hShift⟩)
      cases outer with
      | zero => omega
      | succ outer =>
        cases outer with
        | zero => omega
        | succ outer => exact zero_mul _
    · have h0 := shiftedSpatial_coeff_eq_zero p hp e j (Nat.le_of_not_gt hShift)
      have h1 := shiftedSpatial_coeff_eq_zero Q hQ e j (Nat.le_of_not_gt hShift)
      cases outer with
      | zero => simp [h0]
      | succ outer =>
        cases outer with
        | zero => simp [h0, h1]
        | succ outer => simp
  · exact ite_eq_right ht

end PolynomialSystems
