import SchubertSandwich.PolynomialSystems.Elimination.IsolatedZeroResultantEncoding
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Polynomial
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentConstraintWords
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity

/-! # Constant base coefficients of the negative pure-power perturbation -/

namespace PolynomialSystems

open MvPolynomial
open scoped BigOperators

variable {n b : ℕ}

private theorem negativePurePowers_integer_degree (degree : ℕ) :
    (negativePurePowers (K := ℤ) (n := n) degree).totalDegree ≤ degree := by
  have h := negativePurePowers_degree (n := n) degree
  have hInj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  rw [← map_negativePurePowers (Int.castRingHom ℝ) degree] at h
  simpa only [totalDegree, support_map_of_injective _ hInj] using h

private theorem pureRead_radix_zero_iff {B : ℕ} (hB : 1 < B) (u : Fin b →₀ ℕ)
    (hu : ∀ i, u i < B) : radixExponent B u = 0 ↔ u = 0 := by
  have hz : radixExponent B (0 : Fin b →₀ ℕ) = 0 := by
    rw [radixExponent_eq_sum, Finsupp.sum_zero_index]
  constructor
  · intro h
    exact radixExponent_injective hB hu
      (fun i => by rw [Finsupp.zero_apply]; omega) (h.trans hz.symm)
  · intro h
    rw [h, hz]

/-- The pure-power term's shifted exponent digits still fit the radix under the strict shift
bound. -/
theorem outerPurePencil_shiftDigits {B : ℕ} (j : Fin n) (e : Fin n →₀ ℕ)
    (he : ∀ i, e i < B) (hj : e j + 1 < B) :
    ∀ i : Fin n, (e + Finsupp.single j 1 : Fin n →₀ ℕ) i < B := by
  intro i
  by_cases h : j = i
  · subst i
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using hj
  · simpa only [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right h, Nat.add_zero] using he i

/-- Mapping the coefficient ring places the perturbation in the constant base coefficient. -/
theorem outerPurePowerCoefficient (degree inner : ℕ) (f : Fin n →₀ ℕ) (u : Fin b →₀ ℕ) :
    ((if inner = 0 then (negativePurePowers (K := MvPolynomial (Fin b) ℤ) degree).coeff f else 0) :
      MvPolynomial (Fin b) ℤ).coeff u =
    if inner = 0 ∧ u = 0 then (negativePurePowers (K := ℤ) degree).coeff f else 0 := by
  by_cases hi : inner = 0
  · rw [ite_eq_left hi, ← map_negativePurePowers (C : ℤ →+* MvPolynomial (Fin b) ℤ) degree,
      coeff_map, coeff_C]
    simp only [hi, true_and, eq_comm]
  · simp [hi]

/-- The base coefficient is read at the spatial radix address only at the two zero digits. -/
theorem outerPurePencil_baseCoeff_eq_radixCoeff {B : ℕ} (hB : 1 < B) (degree inner : ℕ)
    (hDegree : degree < B) (f : Fin n →₀ ℕ) (u : Fin b →₀ ℕ)
    (hf : ∀ i, f i < B) (hu : ∀ i, u i < B) :
    ((if inner = 0 then (negativePurePowers (K := MvPolynomial (Fin b) ℤ) degree).coeff f else 0) :
      MvPolynomial (Fin b) ℤ).coeff u =
    if inner = 0 ∧ radixExponent B u = 0 then
      (radixPolynomial B (negativePurePowers (K := ℤ) (n := n) degree)).coeff (radixExponent
        B f) else 0 := by
  rw [outerPurePowerCoefficient]
  have h := coeff_radixPolynomial B hB _ ((negativePurePowers_integer_degree degree).trans_lt
    hDegree) f hf
  simp only [pureRead_radix_zero_iff hB u hu, h]

end PolynomialSystems

namespace RelativizedClasses

end RelativizedClasses
