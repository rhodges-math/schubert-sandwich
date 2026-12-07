import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Schedule.Mathematics
import SchubertSandwich.PolynomialSystems.Elimination.StationarityPolynomial

/-! # Common degree bounds for the stationarity circuits -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Matrix

variable {slots vars cols : ℕ}

/-- Each Gram entry has degree at most twice the common derivative degree bound. -/
theorem stationarityRowsGram_degree_le {first D : ℕ} (hSpatial : first + cols ≤ vars)
    (active : ℕ → Bool) (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ) (hp : ∀ i,
      (p i).totalDegree ≤ D)
    (i j : Fin (slots + 1)) :
    (stationarityRowsGram first hSpatial active p i j).totalDegree ≤ 2 * (D - 1) := by
  unfold stationarityRowsGram gradientGramEntry
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro k _
    apply (totalDegree_mul _ _).trans
    have h (r : Fin (slots + 1)) :
        (stationarityRowsGradient first hSpatial p r k).totalDegree ≤ D - 1 :=
      (pderiv_totalDegree_lt (p r) _).trans (Nat.sub_le_sub_right (hp r) 1)
    simpa only [Nat.two_mul] using Nat.add_le_add (h i) (h j)
  · split <;> simp only [totalDegree_one, totalDegree_zero, Nat.zero_le]

/-- The determinant degree is bounded by the number of rows times the Gram entry degree bound. -/
theorem stationarityRowsGram_det_degree_le {first D : ℕ} (hSpatial : first + cols ≤ vars)
    (active : ℕ → Bool) (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ) (hp : ∀ i,
      (p i).totalDegree ≤ D) :
    (stationarityRowsGram first hSpatial active p).det.totalDegree ≤ (slots + 1) * (2 *
      (D - 1)) := by
  simpa only [Fintype.card_fin] using totalDegree_det_le (stationarityRowsGram first hSpatial
    active p)
    (2 * (D - 1)) (stationarityRowsGram_degree_le hSpatial active p hp)

/-- The sum of squared stationarity rows has degree at most twice their common degree bound. -/
theorem stationarityRowsSquares_degree_le {D : ℕ}
    (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ) (hp : ∀ i, (p i).totalDegree ≤ D) :
    (stationarityRowsSquares p).totalDegree ≤ 2 * D := by
  unfold stationarityRowsSquares
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hp i.succ))

/-- The combined stationarity polynomial fits the common determinant and squares degree bound. -/
theorem stationarityRowsPolynomial_degree_le {first D : ℕ} (hSpatial : first + cols ≤ vars)
    (active : ℕ → Bool) (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ) (hp : ∀ i,
      (p i).totalDegree ≤ D) :
    (stationarityRowsPolynomial first hSpatial active p).totalDegree ≤ (slots + 1) * (2 * D) := by
  unfold stationarityRowsPolynomial
  apply (totalDegree_add _ _).trans
  exact max_le
    ((stationarityRowsGram_det_degree_le hSpatial active p hp).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
    ((stationarityRowsSquares_degree_le p hp).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

end RelativizedClasses
