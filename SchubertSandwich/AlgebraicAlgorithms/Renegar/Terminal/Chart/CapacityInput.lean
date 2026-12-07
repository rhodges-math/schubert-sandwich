import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Output.Semantics
import SchubertSandwich.RealAlgebraicSets.Elimination.OutputAtomBounds

/-! # Degree and weight of the integer derivative tests in the final chart -/

namespace PolynomialSystems

open Polynomial MvPolynomial

/-- The integer polynomials used by the final chart have exactly the
derivative-bank order and no base variables. -/
noncomputable def BlockState.freeChartIntegerTests (state : BlockState []) (D : ℕ) :
    Fin (state.tests * (D + 1)) → MvPolynomial (Fin 1) ℤ :=
  fun i => (uniqueAlgEquiv ℤ (Fin 1)).symm (state.freeProjectionDerivatives D i)

/-- The derivative test's coefficient-sum bound includes the cost of the
univariate representation and the iterated derivative. -/
abbrev freeChartWeight (W D : ℕ) : ℕ := W + D * (D + 1) + 1

private theorem freeChartPolynomial_coeff (p : Polynomial ℤ) (e : Fin 1 →₀ ℕ) :
    ((uniqueAlgEquiv ℤ (Fin 1)).symm p).coeff e = p.coeff (e 0) := by
  rw [coeff_uniqueAlgEquiv_symm, show (default : Fin 1) = 0 from Subsingleton.elim _ _]

private theorem freeChartPolynomial_totalDegree_le (p : Polynomial ℤ) :
    ((uniqueAlgEquiv ℤ (Fin 1)).symm p).totalDegree ≤ p.natDegree := by
  classical
  rw [totalDegree_eq]
  apply Finset.sup_le
  intro e he
  have hc := mem_support_iff.mp he
  rw [freeChartPolynomial_coeff] at hc
  rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one]
  exact le_natDegree_of_ne_zero hc

private theorem freeChartPolynomial_weight_le (p : Polynomial ℤ) :
    (intMagnitudeMeasure.mvCoefficients (Fin 1)).weight ((uniqueAlgEquiv ℤ (Fin 1)).symm p) ≤
      intMagnitudeMeasure.polyCoefficients.weight p := by
  classical
  let P := (uniqueAlgEquiv ℤ (Fin 1)).symm p
  let f : (Fin 1 →₀ ℕ) ↪ ℕ := ⟨fun e => e 0, by
    intro e e' h
    apply Finsupp.ext
    intro j
    simpa only [show j = 0 from Subsingleton.elim _ _] using h⟩
  have hSub : P.support.map f ⊆ p.support := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hj
    exact Polynomial.mem_support_iff.mpr ((freeChartPolynomial_coeff p e) ▸
      (MvPolynomial.mem_support_iff.mp he))
  rw [intMagnitudeMeasure.mvWeight_eq_sum, intMagnitudeMeasure.polyWeight_eq_sum]
  calc
    _ = ∑ j ∈ P.support.map f, (p.coeff j).natAbs := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro e _
      change (((uniqueAlgEquiv ℤ (Fin 1)).symm p).coeff e).natAbs = (p.coeff (e 0)).natAbs
      rw [freeChartPolynomial_coeff]
    _ ≤ _ := Finset.sum_le_sum_of_subset hSub

/-- Each derived univariate polynomial has the stored degree cap. -/
theorem BlockState.freeProjectionDerivatives_degree_le (S : BlockState []) {D : ℕ}
    (hd : ∀ i, (S.polynomial i).totalDegree ≤ D) (i : Fin (S.tests * (D + 1))) :
    (S.freeProjectionDerivatives D i).natDegree ≤ D :=
  indexedDerivativeTest_degree _ D (fun j => (natDegree_freeCoordinatePolynomial_le _).trans
    (hd j)) i

/-- Bound the coefficient sum before either the derivative bank or the
final chart takes a modular image. -/
theorem BlockState.freeProjectionDerivatives_weight_le (S : BlockState []) {D W : ℕ}
    (hd : ∀ i, (S.polynomial i).totalDegree ≤ D) (hw : S.FitsWeight W)
    (i : Fin (S.tests * (D + 1))) :
    WithinExponent (freeChartWeight W D) (intMagnitudeMeasure.polyCoefficients.weight
      (S.freeProjectionDerivatives D i)) := by
  let k := i.val % (D + 1)
  let j : Fin S.tests := ⟨i.val / (D + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr i.isLt⟩
  let p := freeCoordinatePolynomial (S.polynomial j)
  have hD : p.natDegree ≤ D := (natDegree_freeCoordinatePolynomial_le _).trans (hd j)
  have hk : k ≤ D := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have hPower : WithinExponent (D * D) (2 ^ (p.natDegree * k)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hD hk)
  have hP : WithinExponent (D + 1 + W) (intMagnitudeMeasure.polyCoefficients.weight p) :=
    ((WithinExponent.self (D + 1)).mul (show WithinExponent W (2 ^ W) from le_rfl)).narrow
      (weight_freeCoordinatePolynomial_le _ D W (hd j) (hw j))
  have h := (hPower.mul hP).narrow (intMagnitudeMeasure.polyWeight_iterate_derivative_le p k)
  exact h.mono (by rw [freeChartWeight, Nat.mul_add, Nat.mul_one]; omega)

/-- Every integer derivative test has total degree within the terminal state's degree bound. -/
theorem BlockState.freeChartIntegerTests_degree_le (S : BlockState []) {D : ℕ}
    (hd : ∀ i, (S.polynomial i).totalDegree ≤ D) (i : Fin (S.tests * (D + 1))) :
    (S.freeChartIntegerTests D i).totalDegree ≤ D :=
  (freeChartPolynomial_totalDegree_le _).trans (S.freeProjectionDerivatives_degree_le hd i)

/-- The integer derivative tests meet the free chart coefficient weight bound. -/
theorem BlockState.freeChartIntegerTests_weight_le (S : BlockState []) {D W : ℕ}
    (hd : ∀ i, (S.polynomial i).totalDegree ≤ D) (hw : S.FitsWeight W)
    (i : Fin (S.tests * (D + 1))) :
    WithinExponent (freeChartWeight W D) ((intMagnitudeMeasure.mvCoefficients (Fin 1)).weight
      (S.freeChartIntegerTests D i)) :=
  (S.freeProjectionDerivatives_weight_le hd hw i).narrow (freeChartPolynomial_weight_le _)

/-- Coefficient widths have the normalized bound independently of
the width of the padded circuit registers. -/
theorem BlockState.freeDerivative_coeffWidth_le (S : BlockState []) {D W : ℕ}
    (hd : ∀ i, (S.polynomial i).totalDegree ≤ D) (hw : S.FitsWeight W)
    (i : Fin (S.tests * (D + 1))) (j : ℕ) :
    integerMagnitudeWidth ((S.freeProjectionDerivatives D i).coeff j) ≤ freeChartWeight W D + 1 :=
  integerMagnitudeWidth_le_of_abs_le_power
    ((intMagnitudeMeasure.polyWeight_coeff_le _ _).trans (S.freeProjectionDerivatives_weight_le
      hd hw i))

end PolynomialSystems
