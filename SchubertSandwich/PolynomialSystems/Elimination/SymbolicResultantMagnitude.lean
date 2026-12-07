import SchubertSandwich.PolynomialSystems.Elimination.StationarityMagnitude
import SchubertSandwich.PolynomialSystems.Elimination.GradientResultantBaseDegree
import SchubertSandwich.PolynomialSystems.Elimination.MultivariateMapDegree
import Mathlib.Data.Nat.Factorial.Basic

/-! # Bounds on the integer magnitudes exported by the resultant matrix -/

namespace PolynomialSystems

open MvPolynomial
variable {K : Type*} [CommRing K] {n : ℕ}

/-- The deformation line preserves the larger of the two total degrees. -/
theorem polynomialLine_totalDegree_le {σ : Type*} (p q : MvPolynomial σ K)
    (D : ℕ) (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) :
    (polynomialLine p q).totalDegree ≤ D := by
  unfold polynomialLine
  have hP := (totalDegree_map_le Polynomial.C p).trans hp
  have hQ := (totalDegree_map_le Polynomial.C q).trans hq
  apply (totalDegree_add _ _).trans
  refine max_le hP ((totalDegree_mul _ _).trans ?_)
  rw [totalDegree_C, Nat.zero_add]
  exact (totalDegree_sub _ _).trans (max_le hQ hP)

private theorem coeff_resultantLinear_weight_le (D : MagnitudeMeasure K) (e : Fin n →₀ ℕ) :
    (D.mvCoefficients (Option (Fin n))).weight ((resultantLinear (X (R := K))).coeff e) ≤ n + 1 :=
      by
  classical
  let E := D.mvCoefficients (Option (Fin n))
  rw [coeff_resultantLinear]
  apply (E.weight_add _ _).trans
  have h₀ : E.weight (if 0 = e then X none else 0) ≤ 1 := by
    split
    · exact (D.mvWeight_X none).le
    · exact E.weight_zero.le.trans (Nat.zero_le _)
  have h₁ : E.weight (∑ i : Fin n, if Finsupp.single i 1 = e then X (some i) else 0) ≤ n := by
    calc
      _ ≤ ∑ i : Fin n, E.weight (if Finsupp.single i 1 = e then X (some i) else 0) :=
        E.weight_sum_le _ _
      _ ≤ ∑ _ : Fin n, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        split
        · exact (D.mvWeight_X (some i)).le
        · exact E.weight_zero.le.trans (Nat.zero_le _)
      _ = _ := by simp
  exact (Nat.add_le_add h₀ h₁).trans_eq (Nat.add_comm _ _)

/-- The ordinary determinant bound applies to the prescribed resultant columns. -/
theorem symbolicResultant_weight_le (D : MagnitudeMeasure K)
    (f : Fin n → MvPolynomial (Fin n) K) (d B : ℕ) (hB : n + 1 ≤ B)
    (hf : ∀ i, (D.mvCoefficients (Fin n)).weight (f i) ≤ B) :
    let N := resultantMatrixBound n d
    (D.mvCoefficients (Option (Fin n))).weight (symbolicResultant f d) ≤ N.factorial * B ^ N := by
  classical
  dsimp only
  let E := D.mvCoefficients (Option (Fin n))
  let G := fun i => map (C (σ := Option (Fin n))) (f i)
  let A := affineResultantMatrix G d X
  have hZero : E.weight 0 ≤ B := E.weight_zero.le.trans (Nat.zero_le _)
  have hA (r s : TruncatedExponent (Fin n) (affineResultantDegree n d)) : E.weight (A r s) ≤ B := by
    change E.weight (affineResultantMatrix G d X r s) ≤ B
    by_cases hs : (resultantExcessCoordinates s.val d).Nonempty
    · rw [affineResultantMatrix_equation_entry _ _ _ _ _ hs]
      split
      · simp only [G, coeff_map]
        change (D.mvCoefficients (Option (Fin n))).weight (C _) ≤ B
        rw [D.mvWeight_C]
        exact (D.mvWeight_coeff_le _ _).trans (hf _)
      · exact hZero
    · rw [affineResultantMatrix_linear_entry _ _ _ _ _ hs]
      split
      · exact (coeff_resultantLinear_weight_le D _).trans hB
      · exact hZero
  apply (E.weight_det_le A B hA).trans
  have hIndex := card_truncatedExponent_le (n := n) (affineResultantDegree n d)
  exact Nat.mul_le_mul (Nat.factorial_le hIndex)
    (Nat.pow_le_pow_right (by omega : 0 < B) hIndex)

end PolynomialSystems
