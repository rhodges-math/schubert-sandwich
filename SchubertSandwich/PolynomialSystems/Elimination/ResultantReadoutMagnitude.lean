import SchubertSandwich.PolynomialSystems.Elimination.SymbolicResultantMagnitude

/-! # Magnitudes of projected coefficients from the nested resultant -/

namespace PolynomialSystems

open MvPolynomial
variable {K σ : Type*} [CommRing K] {n : ℕ}

private theorem nestedCoefficient_weight_le (D : MagnitudeMeasure K)
    (p : MvPolynomial σ (Polynomial (Polynomial K))) (k j : ℕ) :
    (D.mvCoefficients σ).weight (nestedCoefficient p k j) ≤
      (D.polyCoefficients.polyCoefficients.mvCoefficients σ).weight p := by
  classical
  unfold nestedCoefficient
  rw [(D.polyCoefficients.polyCoefficients).mvWeight_eq_sum]
  apply ((D.mvCoefficients σ).weight_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro e _
  rw [D.mvWeight_monomial]
  exact (D.polyWeight_coeff_le _ _).trans (D.polyCoefficients.polyWeight_coeff_le _ _)

private theorem optionEquivLeft_weight_le (D : MagnitudeMeasure K)
    (p : MvPolynomial (Option σ) K) :
    (D.mvCoefficients σ).polyCoefficients.weight (optionEquivLeft K σ p) ≤ (D.mvCoefficients
      _).weight p := by
  let V := D.mvCoefficients σ
  let E := V.polyCoefficients
  have h := D.weight_ringHom_le E (optionEquivLeft K σ).toRingHom p 1
    (fun r => by
      change E.weight (optionEquivLeft K σ (C r)) ≤ D.weight r
      rw [optionEquivLeft_C, V.polyWeight_C, D.mvWeight_C]) le_rfl
    (fun i => by
      change E.weight (optionEquivLeft K σ (X i)) ≤ 1
      cases i with
      | none => rw [optionEquivLeft_X_none, V.polyWeight_X]
      | some i => rw [optionEquivLeft_X_some, V.polyWeight_C, D.mvWeight_X])
  change E.weight ((optionEquivLeft K σ).toRingHom p) ≤ _
  simpa only [one_pow, Nat.mul_one] using h

private theorem dropLiftCoefficient_weight_le (D : MagnitudeMeasure K)
    (p : MvPolynomial (Option (Fin (n + 1))) K) (ell : ℕ) :
    (D.mvCoefficients _).weight (dropLiftCoefficient p ell) ≤ (D.mvCoefficients _).weight p := by
  unfold dropLiftCoefficient
  apply ((D.mvCoefficients _).polyWeight_coeff_le _ ell).trans
  exact (optionEquivLeft_weight_le D _).trans (D.mvWeight_rename_le _ p)

private theorem gradientPencil_weight_le (D : MagnitudeMeasure K)
    (p : MvPolynomial (Fin n) (Polynomial K)) (q : MvPolynomial (Fin n) K)
    (H A B : ℕ) (hp : p.totalDegree ≤ H) (hq : q.totalDegree ≤ H)
    (hA : (D.polyCoefficients.mvCoefficients (Fin n)).weight p ≤ A)
    (hB : (D.mvCoefficients (Fin n)).weight q ≤ B) (i : Fin n) :
    (D.polyCoefficients.polyCoefficients.mvCoefficients (Fin n)).weight (gradientPencil p q i) ≤
      H * (2 * A + B) := by
  let E := D.polyCoefficients
  let q' := map Polynomial.C q
  have hq' : q'.totalDegree ≤ H := (totalDegree_map_le Polynomial.C q).trans hq
  have hB' : (E.mvCoefficients (Fin n)).weight q' ≤ B :=
    (D.mvWeight_map_le E _ (fun r => (D.polyWeight_C r).le) _).trans hB
  exact ((E.polyCoefficients).mvWeight_pderiv_le (polynomialLine p q') i).trans
    (Nat.mul_le_mul (polynomialLine_totalDegree_le _ _ _ hp hq')
      ((polynomialLine_weight_le E _ _).trans (Nat.add_le_add (Nat.mul_le_mul_left _ hA) hB')))

/-- The bit-size estimate keeps the three coefficient reads within the
coefficient norm of the determinant. -/
theorem projectedGradientCoefficient_weight_le (D : MagnitudeMeasure K)
    (p : MvPolynomial (Fin (n + 1)) (Polynomial K)) (q : MvPolynomial (Fin (n + 1)) K)
    (d H A B k j ell : ℕ) (hp : p.totalDegree ≤ H) (hq : q.totalDegree ≤ H)
    (hA : (D.polyCoefficients.mvCoefficients (Fin (n + 1))).weight p ≤ A)
    (hB : (D.mvCoefficients (Fin (n + 1))).weight q ≤ B) :
    let N := resultantMatrixBound (n + 1) d
    (D.mvCoefficients _).weight (projectedGradientCoefficient p q d k j ell) ≤
      N.factorial * (max (n + 2) (H * (2 * A + B))) ^ N := by
  dsimp only
  unfold projectedGradientCoefficient
  apply (dropLiftCoefficient_weight_le D _ _).trans
  apply (nestedCoefficient_weight_le D _ _ _).trans
  apply symbolicResultant_weight_le _ _ _ _ (le_max_left _ _)
  intro i
  exact (gradientPencil_weight_le D p q H A B hp hq hA hB i).trans (le_max_right _ _)

end PolynomialSystems
