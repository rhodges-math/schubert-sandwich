import SchubertSandwich.RealAlgebraicSets.Elimination.OutputFromFreeState
import SchubertSandwich.RealAlgebraicSets.Elimination.BlockCoefficientWidth

/-! # Derivative signs retain the degree and bit-width bounds of the free state -/

namespace PolynomialSystems

open Polynomial

/-- Interpreting the sole variable as univariate preserves its weight bound. -/
theorem weight_freeCoordinatePolynomial_le (p : MvPolynomial (Fin 1) ℤ) (D W : ℕ)
    (hD : p.totalDegree ≤ D) (hW : (intMagnitudeMeasure.mvCoefficients (Fin 1)).weight p ≤ 2 ^ W) :
    intMagnitudeMeasure.polyCoefficients.weight (freeCoordinatePolynomial p) ≤ (D + 1) * 2 ^ W := by
  let q := freeCoordinatePolynomial p
  have hDeg : q.natDegree ≤ D := (natDegree_freeCoordinatePolynomial_le p).trans hD
  have hSup : q.support.card ≤ D + 1 := by
    have h := Finset.card_le_card (Polynomial.supp_subset_range (lt_of_le_of_lt hDeg
      (Nat.lt_succ_self D)))
    simpa only [Finset.card_range] using h
  have hCoeff (j : ℕ) : (q.coeff j).natAbs ≤ 2 ^ W := by
    change ((MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) p : Polynomial ℤ).coeff j).natAbs ≤ _
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    exact (intMagnitudeMeasure.mvWeight_coeff_le _ _).trans hW
  rw [intMagnitudeMeasure.polyWeight_eq_sum]
  calc
    _ ≤ ∑ _ ∈ q.support, 2 ^ W := Finset.sum_le_sum (fun j _ => hCoeff j)
    _ = q.support.card * 2 ^ W := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hSup

/-- An integer bounded by a binary power has a corresponding magnitude-width bound. -/
theorem integerMagnitudeWidth_le_of_abs_le_power {a : ℤ} {W : ℕ} (ha : a.natAbs ≤ 2 ^ W) :
    integerMagnitudeWidth a ≤ W + 1 := by
  unfold integerMagnitudeWidth
  apply Nat.add_le_add_right
  have h := Nat.log_mono_right (b := 2) ha
  simpa only [← Nat.log2_eq_log_two, Nat.log2_two_pow] using h

/-- Each emitted derivative test has degree at most the stored degree and
adds only a quadratic degree term to the stored coefficient width. -/
theorem freeDerivative_atomBounds (p : MvPolynomial (Fin 1) ℤ) (D W : ℕ) (j : Fin (D + 1))
    (hD : p.totalDegree ≤ D) (hW : (intMagnitudeMeasure.mvCoefficients (Fin 1)).weight p ≤ 2 ^ W) :
    let f := (derivative^[j.val]) (freeCoordinatePolynomial p)
    f.natDegree ≤ D ∧ ∀ i, integerMagnitudeWidth (f.coeff i) ≤ W + D + D * D + 2 := by
  dsimp only
  let q := freeCoordinatePolynomial p
  have hQ : q.natDegree ≤ D := (natDegree_freeCoordinatePolynomial_le p).trans hD
  have hJ : j.val ≤ D := Nat.le_of_lt_succ j.isLt
  refine ⟨(natDegree_iterate_derivative _ _).trans ((Nat.sub_le _ _).trans hQ), fun i => ?_⟩
  have hWeight := intMagnitudeMeasure.polyWeight_iterate_derivative_le q j.val
  have hQWeight : WithinExponent (D + 1 + W) (intMagnitudeMeasure.polyCoefficients.weight q) :=
    ((WithinExponent.self (D + 1)).mul (show WithinExponent W (2 ^ W) from le_rfl)).narrow
      (weight_freeCoordinatePolynomial_le p D W hD hW)
  have hCap : WithinExponent (D * D + (D + 1 + W))
      (intMagnitudeMeasure.polyCoefficients.weight ((derivative^[j.val]) q)) :=
    ((show WithinExponent (D * D) (2 ^ (q.natDegree * j.val)) from
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hQ hJ)).mul hQWeight).narrow hWeight
  have hi := integerMagnitudeWidth_le_of_abs_le_power <|
    (intMagnitudeMeasure.polyWeight_coeff_le ((derivative^[j.val]) q) i).trans hCap
  exact hi.trans (by omega)

end PolynomialSystems
