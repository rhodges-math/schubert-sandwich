import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Schedule.Degrees
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.GridMagnitude
import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds

/-! # Sample bit budgets for the stationarity Gram determinant -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Matrix WithinExponent

variable {slots vars cols first D W : ℕ}

private noncomputable abbrev weight := intMagnitudeMeasure.mvCoefficients (Fin vars)

/-- The Gram entry weight is bounded by the row weights, degree cap and derivative count. -/
theorem stationarityRowsGram_weight_le (hSpatial : first + cols ≤ vars)
    (active : ℕ → Bool) (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ)
    (hp : ∀ i, (p i).totalDegree ≤ D) (hW : ∀ i, WithinExponent W (weight.weight (p i)))
    (i j : Fin (slots + 1)) :
    WithinExponent (cols + (D + W + (D + W)) + 1) (weight.weight (stationarityRowsGram first
      hSpatial active p i j)) := by
  let G := stationarityRowsGradient first hSpatial p
  have hGrad (i : Fin (slots + 1)) (c : Fin cols) : WithinExponent (D + W) (weight.weight
    (G i c)) :=
    ((WithinExponent.self D).mul (hW i)).narrow
      ((intMagnitudeMeasure.mvWeight_pderiv_le (p i) _).trans (Nat.mul_le_mul_right _ (hp i)))
  let e := D + W + (D + W)
  have hSum : weight.weight (∑ c, G i c * G j c) ≤ cols * 2 ^ e := by
    refine (weight.weight_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _c : Fin cols, 2 ^ e := Finset.sum_le_sum (fun c _ =>
        ((hGrad i c).mul (hGrad j c)).narrow (weight.weight_mul _ _))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  let c : MvPolynomial (Fin vars) ℤ := if i = j ∧ active i.val = false then 1 else 0
  have hC : weight.weight c ≤ 1 := by
    dsimp only [c]
    split <;> simp only [weight.weight_one, weight.weight_zero, le_refl, Nat.zero_le]
  change WithinExponent (cols + e + 1) (weight.weight ((∑ c, G i c * G j c) + c))
  have hExp : WithinExponent e (2 ^ e) := le_rfl
  exact (((WithinExponent.self cols).mul hExp).narrow hSum).succ.narrow
    ((weight.weight_add _ _).trans (Nat.add_le_add_left hC _))

/-- The Gram determinant weight is bounded by the entry weights and the number of rows. -/
theorem stationarityRowsGram_det_weight_le (hSpatial : first + cols ≤ vars)
    (active : ℕ → Bool) (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ)
    (hp : ∀ i, (p i).totalDegree ≤ D) (hW : ∀ i, WithinExponent W (weight.weight (p i))) :
    WithinExponent ((slots + 1) * (slots + 1) + (cols + (D + W + (D + W)) + 1) * (slots + 1))
      (weight.weight (stationarityRowsGram first hSpatial active p).det) := by
  let T := slots + 1
  let e := cols + (D + W + (D + W)) + 1
  have h : WithinExponent e (2 ^ e) := le_rfl
  have hDet := weight.weight_det_le (stationarityRowsGram first hSpatial active p) (2 ^ e)
    (stationarityRowsGram_weight_le hSpatial active p hp hW)
  rw [Fintype.card_fin] at hDet
  exact (((WithinExponent.self T).factorial).mul (h.pow T)).narrow hDet

/-- The consecutive integer-grid values fit the standard determinant sample budget. -/
theorem stationarityRowsGram_sample_le {B : ℕ} (hB : 1 < B) (hSpatial : first + cols ≤ vars)
    (active : ℕ → Bool) (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ)
    (hp : ∀ i, (p i).totalDegree ≤ D) (hW : ∀ i, WithinExponent W (weight.weight (p i)))
    (hDegree : (slots + 1) * (2 * (D - 1)) < B) (i : Fin (B ^ vars)) :
    |(radixMatrixSample B (stationarityRowsGram first hSpatial active p) (i.val : ℤ)).det| ≤
      (2 : ℤ) ^ ((slots + 1) * (slots + 1) + (cols + (D + W + (D + W)) + 1) * (slots + 1) +
        (B ^ vars) ^ 2) :=
  radixGridSampleAbs_le B hB _ ((stationarityRowsGram_det_degree_le hSpatial active p hp).trans_lt
    hDegree) _
    (stationarityRowsGram_det_weight_le hSpatial active p hp hW) i

end RelativizedClasses
