import SchubertSandwich.PolynomialSystems.Elimination.StationarityBaseDegree
import SchubertSandwich.PolynomialSystems.Elimination.ProjectedResultantAddressBounds

/-! # Base degree through a nested gradient resultant and its coefficient readouts -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Each equation column contributes the base degree of one equation
coefficient. The symbolic linear columns contribute degree zero. -/
theorem symbolicResultant_baseDegree_le (D : DegreeMeasure K)
    (f : Fin n → MvPolynomial (Fin n) K) (d B : ℕ) (hf : ∀ j, D.mvCoeffDegree (f j) ≤ B) :
    D.mvCoeffDegree (symbolicResultant f d) ≤ resultantMatrixBound n d * B := by
  classical
  let E := D.mvCoefficients (Option (Fin n))
  let g (j : Fin n) : MvPolynomial (Fin n) (MvPolynomial (Option (Fin n)) K) := map C (f j)
  let A := affineResultantMatrix g d X
  have hZero : E.degree 0 ≤ B := E.degree_zero.le.trans (Nat.zero_le _)
  have hLinear (e : Fin n →₀ ℕ) : E.degree ((resultantLinear X).coeff e) ≤ B := by
    rw [coeff_resultantLinear]
    apply (E.degree_add _ _).trans
    apply max_le
    · split
      · exact (D.mvCoeffDegree_X none).le.trans (Nat.zero_le _)
      · exact hZero
    · apply E.degree_sum_le
      intro i _
      split
      · exact (D.mvCoeffDegree_X (some i)).le.trans (Nat.zero_le _)
      · exact hZero
  have hA (r s : TruncatedExponent (Fin n) (affineResultantDegree n d)) : E.degree (A r s) ≤ B := by
    change E.degree (affineResultantMatrix g d X r s) ≤ B
    by_cases hs : (resultantExcessCoordinates s.val d).Nonempty
    · rw [affineResultantMatrix_equation_entry _ _ _ _ _ hs]
      split
      · simp only [g, coeff_map]
        exact (D.mvCoeffDegree_const_le _).trans ((D.mvCoeff_degree_le _ _).trans (hf _))
      · exact hZero
    · rw [affineResultantMatrix_linear_entry _ _ _ _ _ hs]
      split
      · exact hLinear _
      · exact hZero
  exact (E.degree_det_le A B hA).trans (Nat.mul_le_mul_right _ (card_truncatedExponent_le _))

/-- The perturbation and the coordinate derivatives introduce no additional
degree in the original coefficient variables. -/
theorem gradientPencil_baseDegree_le (D : DegreeMeasure K)
    (p : MvPolynomial (Fin n) (Polynomial K)) (q : MvPolynomial (Fin n) K) (i : Fin n)
    (B : ℕ) (hp : D.polyCoefficients.mvCoeffDegree p ≤ B) (hq : D.mvCoeffDegree q ≤ B) :
    D.polyCoefficients.polyCoefficients.mvCoeffDegree (gradientPencil p q i) ≤ B := by
  let E := D.polyCoefficients
  have h : E.mvCoeffDegree (map Polynomial.C q) ≤ B :=
    (D.mvCoeffDegree_map_le E Polynomial.C D.polyCoeffDegree_const_le q).trans hq
  exact ((E.polyCoefficients).mvCoeffDegree_pderiv_le _ _).trans (polynomialLine_baseDegree_le E p
    _ hp h)

/-- Reading the three selected coefficients preserves the original-degree cap. -/
theorem projectedGradient_baseDegree_le (D : DegreeMeasure K)
    (p : MvPolynomial (Fin (n + 1)) (Polynomial K)) (q : MvPolynomial (Fin (n + 1)) K)
    (d B k j ell : ℕ) (hp : D.polyCoefficients.mvCoeffDegree p ≤ B) (hq : D.mvCoeffDegree q ≤ B) :
    D.mvCoeffDegree (projectedGradientCoefficient p q d k j ell) ≤ resultantMatrixBound (n + 1) d
      * B := by
  let F := gradientPencil p q
  let R := symbolicResultant F d
  let T := nestedCoefficient R k j
  calc
    _ ≤ D.mvCoeffDegree (rename (dropLiftCoordinateEquiv n) T) := D.mvCoeffDegree_optionCoeff_le _ _
    _ ≤ D.mvCoeffDegree T := D.mvCoeffDegree_rename_le T _ (dropLiftCoordinateEquiv n).injective
    _ ≤ D.polyCoefficients.polyCoefficients.mvCoeffDegree R :=
      D.mvCoeffDegree_nestedCoefficient_le _ _ _
    _ ≤ _ := symbolicResultant_baseDegree_le _ F d B (fun i => gradientPencil_baseDegree_le D p q
      i B hp hq)

end PolynomialSystems
