import SchubertSandwich.PolynomialSystems.Elimination.MvPolynomialMagnitude
import SchubertSandwich.PolynomialSystems.Elimination.ResultantMatrixAddresses
import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds
import SchubertSandwich.PolynomialSystems.Renegar

/-! # Initial coefficient magnitude from the input fit conditions -/

namespace PolynomialSystems

open MvPolynomial

/-- A bound on the magnitude width gives a power-of-two bound on an integer. -/
theorem int_abs_le_pow_of_magnitudeWidth {x : ℤ} {W : ℕ} (h : integerMagnitudeWidth x ≤ W) :
    x.natAbs ≤ 2 ^ W := by
  by_cases hz : x.natAbs = 0
  · rw [hz]
    exact Nat.zero_le _
  · exact ((Nat.log2_lt hz).mp (Nat.lt_of_succ_le h)).le

/-- The support injects into the bounded coordinate box of exponents. -/
theorem card_polynomialSupport_le {n : ℕ} (p : MvPolynomial (Fin n) ℤ) (D : ℕ) (hD : p.totalDegree
  ≤ D) :
    p.support.card ≤ (D + 1) ^ n := by
  classical
  let f : p.support → TruncatedExponent (Fin n) D := fun e =>
    ⟨e.val, (le_totalDegree e.property).trans hD⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (congrArg (fun e : TruncatedExponent (Fin n) D => e.val) hab)
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at h
  exact h.trans (card_truncatedExponent_le _)

/-- A common word magnitude for all input polynomials. -/
theorem RealQEFormula.input_weight_le (input : RealQEFormula) (degreeBound coefficientWidth s : ℕ)
    (hSize : input.geometrySize degreeBound + 2 ≤ s) (hFit : input.Fits degreeBound
      coefficientWidth)
    (i : Fin input.atomCount) :
    (intMagnitudeMeasure.mvCoefficients _).weight (input.polynomial i) ≤ 2 ^ (coefficientWidth + s
      * s) := by
  classical
  let n := quantifiedVariableCount input.blocks + 1
  let p := input.polynomial i
  have hs : degreeBound + 1 ≤ s ∧ n ≤ s := by
    dsimp only [n, RealQEFormula.geometrySize] at hSize ⊢
    omega
  have hCard := card_polynomialSupport_le p degreeBound (hFit.1 i)
  have hPow : (degreeBound + 1) ^ n ≤ 2 ^ (s * s) := by
    have hS : WithinExponent s (degreeBound + 1) := (WithinExponent.self s).narrow hs.1
    exact (hS.pow n).mono (Nat.mul_le_mul_left _ hs.2)
  rw [intMagnitudeMeasure.mvWeight_eq_sum]
  calc
    _ ≤ ∑ _ ∈ p.support, 2 ^ coefficientWidth := Finset.sum_le_sum (fun j _ =>
      int_abs_le_pow_of_magnitudeWidth (hFit.2 i j))
    _ = p.support.card * 2 ^ coefficientWidth := by simp
    _ ≤ 2 ^ (s * s) * 2 ^ coefficientWidth := Nat.mul_le_mul_right _ (hCard.trans hPow)
    _ = _ := by rw [← Nat.pow_add, Nat.add_comm]

end PolynomialSystems
