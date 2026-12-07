import SchubertSandwich.PolynomialSystems.Elimination.StationarityMagnitude
import SchubertSandwich.PolynomialSystems.Elimination.FiniteLiftedSigns
import SchubertSandwich.PolynomialSystems.Elimination.IsolatedZeroResultantEncoding

/-! # Magnitude bounds for lifted signs and the diagonal perturbation -/

namespace PolynomialSystems

open MvPolynomial
variable {K ι : Type*} [CommRing K] {n : ℕ}

/-- The added sign coordinate bounds the weight of a lifted constraint. -/
theorem finiteLiftedSignTest_weight_le (D : MagnitudeMeasure K) (g : ι → MvPolynomial (Fin n) K)
    (B : ℕ) (hB : 1 ≤ B) (hg : ∀ i, (D.mvCoefficients (Fin n)).weight (g i) ≤ B)
    (r : LiftedSignTest ι) :
    (D.mvCoefficients (Fin (n + 1))).weight (finiteLiftedSignTest g r) ≤ B + 1 := by
  unfold finiteLiftedSignTest
  apply (D.mvWeight_rename_le _ _).trans
  let E := D.mvCoefficients (Option (Fin n))
  have hOne : E.weight (1 : MvPolynomial (Option (Fin n)) K) = 1 := E.weight_one
  have hX : E.weight (X none) = 1 := D.mvWeight_X none
  rcases r with ⟨_ | ⟨j, i⟩, negated⟩
  · have h := (E.weight_sub_le (X none) 1).trans (Nat.add_le_add hX.le hOne.le |>.trans
      (Nat.add_le_add_right hB 1))
    change E.weight (if negated then -(X none - 1) else X none - 1) ≤ B + 1
    split
    · rw [E.weight_neg]
      exact h
    · exact h
  · let p := rename some (g i)
    let value := if j = 0 then p else if j = 1 then X none * p - 1 else X none * p + 1
    have hp : E.weight p ≤ B := (D.mvWeight_rename_le some (g i)).trans (hg i)
    have hMul : E.weight (X none * p) ≤ B := (E.weight_mul _ _).trans (by
      rw [hX, Nat.one_mul]
      exact hp)
    have hValue : E.weight value ≤ B + 1 := by
      unfold value
      split
      · exact hp.trans (Nat.le_succ _)
      · split
        · exact (E.weight_sub_le _ _).trans (Nat.add_le_add hMul hOne.le)
        · exact (E.weight_add _ _).trans (Nat.add_le_add hMul hOne.le)
    change E.weight (if negated then -value else value) ≤ B + 1
    split
    · rw [E.weight_neg]
      exact hValue
    · exact hValue

/-- The diagonal moment polynomial has bounded weight at a bounded row address. -/
theorem diagonalMomentConstraint_weight_le (D : MagnitudeMeasure K) (d : ℕ) (a : K)
    (A : ℕ) (hA : 1 ≤ A) (ha : D.weight a ≤ A) :
    (D.mvCoefficients (Fin n)).weight (diagonalMomentConstraint d a) ≤ 1 + n * A ^ n := by
  let E := D.mvCoefficients (Fin n)
  unfold diagonalMomentConstraint
  apply (E.weight_add _ _).trans
  rw [E.weight_one]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ j : Fin n, E.weight (C (a ^ (j.val + 1)) * X j ^ d) := E.weight_sum_le _ _
    _ ≤ ∑ _ : Fin n, A ^ n := by
      apply Finset.sum_le_sum
      intro j _
      apply (E.weight_mul _ _).trans
      rw [D.mvWeight_C, ← Nat.mul_one (A ^ n)]
      apply Nat.mul_le_mul
      · exact (D.weight_pow_le _ _).trans ((Nat.pow_le_pow_left ha _).trans
          (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one hA) (Nat.succ_le_of_lt j.isLt)))
      · exact (E.weight_pow_le _ _).trans (by rw [D.mvWeight_X, one_pow])
    _ = _ := by simp

/-- The weight of a sum of negative pure powers is bounded by the coordinate count. -/
theorem negativePurePowers_weight_le (D : MagnitudeMeasure K) (d : ℕ) :
    (D.mvCoefficients (Fin n)).weight (negativePurePowers d) ≤ n := by
  let E := D.mvCoefficients (Fin n)
  change E.weight (-∑ j : Fin n, X j ^ d) ≤ _
  rw [E.weight_neg]
  calc
    _ ≤ ∑ j : Fin n, E.weight (X j ^ d) := E.weight_sum_le _ _
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum (fun j _ =>
      (E.weight_pow_le _ _).trans (by rw [D.mvWeight_X, one_pow]))
    _ = _ := by simp

end PolynomialSystems
