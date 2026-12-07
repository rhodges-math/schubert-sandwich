import SchubertSandwich.PolynomialSystems.Elimination.ChartMagnitude
import SchubertSandwich.PolynomialSystems.Elimination.SamplingProjectionTests

/-! # Coefficient magnitudes of chart signs and all Gram projection tests -/

namespace PolynomialSystems

open MvPolynomial Polynomial Matrix
variable {K : Type*} [CommRing K] {m n d : ℕ}

private theorem homogenizeAt_weight_le (D : MagnitudeMeasure K) (p : MvPolynomial (Fin n) K) (d :
  ℕ) :
    (D.mvCoefficients (Option (Fin n))).weight (homogenizeAt d p) ≤ (D.mvCoefficients (Fin
      n)).weight p := by
  classical
  let E := D.mvCoefficients (Option (Fin n))
  let f : TruncatedExponent (Fin n) d ↪ (Fin n →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  let S := Finset.univ.map f
  have hP : (∑ e : TruncatedExponent (Fin n) d, D.weight (p.coeff e.val)) ≤ (D.mvCoefficients (Fin
    n)).weight p := by
    calc
      _ = ∑ e ∈ S, D.weight (p.coeff e) := (Finset.sum_map _ _ _).symm
      _ ≤ ∑ e ∈ S ∪ p.support, D.weight (p.coeff e) :=
        Finset.sum_le_sum_of_subset (Finset.subset_union_left)
      _ = _ := by
        rw [D.mvWeight_eq_sum p]
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro e _ he
        rw [notMem_support_iff.mp he, D.weight_zero]
  unfold homogenizeAt
  apply (E.weight_sum_le _ _).trans
  apply LE.le.trans _ hP
  apply Finset.sum_le_sum
  intro e _
  apply (E.weight_mul _ _).trans
  conv_rhs => rw [← Nat.mul_one (D.weight (p.coeff e))]
  apply Nat.mul_le_mul
  · exact (D.mvWeight_rename_le _ _).trans (D.mvWeight_monomial _ _).le
  · exact (E.weight_pow_le _ _).trans (by rw [D.mvWeight_X, one_pow])

/-- Homogenized chart substitution bounds the weight of an input test. -/
theorem sampleChartTest_weight_le (D : MagnitudeMeasure K) (g : Fin m → MvPolynomial (Fin n) K)
    (s : SamplingShape m n d) (A B : ℕ)
    (hA : (D.mvCoefficients (Option (Fin n))).weight (sampleResultantCoefficient g s) ≤ A)
    (i : Fin m) (hB : (D.mvCoefficients (Fin n)).weight (g i) ≤ B) :
    D.polyCoefficients.weight (sampleChartTest g s i) ≤ B * samplingCoordinateWeight n d A ^ d := by
  let T := homogenizeAt d (g i)
  let W := D.polyCoefficients
  let U := sampleChartCoordinates g s
  let B' := samplingCoordinateWeight n d A
  have h : 1 ≤ B' := Nat.le_add_right _ _
  have hT := D.weight_eval₂_le W Polynomial.C U T B'
    (fun r => (D.polyWeight_C r).le) h (sampleChartCoordinates_weight_le D g s A hA)
  apply hT.trans
  exact Nat.mul_le_mul ((homogenizeAt_weight_le D _ _).trans hB)
    (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one h) (homogenizeAt_isHomogeneous d (g
      i)).totalDegree_le)

/-- This weight bound includes both chart coordinates and substituted tests. -/
abbrev samplingTestWeight (n d A B : ℕ) : ℕ :=
  2 ^ sampleFactorBound n d * (A * samplingDirectionWeight n d) +
  (samplingCoordinateWeight n d A + B * samplingCoordinateWeight n d A ^ d)

/-- The derivative, denominator, and chart signs satisfy one common test weight bound. -/
theorem samplingTestPolynomial_weight_le (D : MagnitudeMeasure K) (g : Fin m → MvPolynomial (Fin
  n) K)
    (s : SamplingShape m n d) (A B : ℕ)
    (hA : (D.mvCoefficients (Option (Fin n))).weight (sampleResultantCoefficient g s) ≤ A)
    (hg : ∀ i, (D.mvCoefficients (Fin n)).weight (g i) ≤ B) (a : SamplingTestTarget m) :
    D.polyCoefficients.weight (samplingTestPolynomial g s a) ≤ samplingTestWeight n d A B := by
  rcases a with _ | (_ | i)
  · change D.polyCoefficients.weight (sampleParameterPolynomial g s).derivative ≤ _
    rw [← hasseDeriv_one]
    exact (D.polyWeight_hasseDeriv_le _ _).trans ((Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (sampleParameterPolynomial_degree_le g s))
      (sampleParameterPolynomial_weight_le D g s A hA)).trans (Nat.le_add_right _ _))
  · exact (sampleChartCoordinates_weight_le D g s A hA none).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  · exact (sampleChartTest_weight_le D g s A B hA i (hg i)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

end PolynomialSystems
