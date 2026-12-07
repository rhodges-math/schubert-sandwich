import SchubertSandwich.LinearProgramming.Matrix.InverseSums
import SchubertSandwich.LinearProgramming.Words.Bounds

/-! # Signed widths for exact inverse comparison tests

One conservative polynomial width covers both the total inverse computations
and every cleared conditioning or strict-inner comparison difference.
-/

namespace LinearProgramming

/-- A common width for inverse outputs, bounded vector actions and all comparison differences. -/
def inverseTestWidth (d u v t q r e x : ℕ) : ℕ :=
  2 * inverseWordWidth d u v + t + q + r + e + x + 16

/-- The test width includes the inverse-vector action's input budget. -/
theorem inverseTestWidth_action {d u v t q r e x W : ℕ}
    (hW : inverseTestWidth d u v t q r e x ≤ W) : inverseWordWidth d u v + x ≤ W := by
  unfold inverseTestWidth at hW
  omega

/-- Every safe cleared conditioning difference fits the common test width. -/
theorem inverseTest_good_fits {B : ℕ → ℕ → ℤ} {d u v t q r e x W : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (b Q : ℤ)
    (hb : |b| ≤ (2 : ℤ) ^ t) (hQ : |Q| ≤ (2 : ℤ) ^ q)
    (hW : inverseTestWidth d u v t q r e x ≤ W) (i : ℕ) :
    Fits W (4 * safeInverseRowSum B d D i * b - safeInverseDen B d * Q) := by
  apply fits_of_abs_le_two_pow
    (abs_goodComparison_le (safeInverseRowSum_abs_le hB D hD i) hb
      (safeInverseDen_abs_le hB) hQ)
  unfold inverseTestWidth inverseWordWidth at hW
  omega

/-- Every safe cleared inner-row difference fits the common test width. -/
theorem inverseTest_innerRow_fits {B : ℕ → ℕ → ℤ} {d u v t q r e x W : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (R E : ℤ)
    (hR : |R| ≤ (2 : ℤ) ^ r) (hE : |E| ≤ (2 : ℤ) ^ e)
    (hW : inverseTestWidth d u v t q r e x ≤ W) (j : ℕ) :
    Fits W (2 * safeInverseRowSum B d D j * E - safeInverseDen B d * R) := by
  apply fits_of_abs_le_two_pow
    (abs_innerRowComparison_le (safeInverseRowSum_abs_le hB D hD j) hE
      (safeInverseDen_abs_le hB) hR)
  unfold inverseTestWidth inverseWordWidth at hW
  omega

/-- Every safe cleared inner-coordinate difference fits the common test width. -/
theorem inverseTest_innerCoord_fits {B : ℕ → ℕ → ℤ} {d u v t q r e x W : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (X : ℕ → ℤ) (hX : ∀ j < d, |X j| ≤ (2 : ℤ) ^ x)
    (R : ℤ) (hR : |R| ≤ (2 : ℤ) ^ r)
    (hW : inverseTestWidth d u v t q r e x ≤ W) (i : ℕ) :
    Fits W (|safeInverseMulVecNum B d D X i| - safeInverseDen B d * R) := by
  apply fits_of_abs_le_two_pow
    (abs_innerCoordComparison_le (safeInverseMulVecNum_abs_le hB D hD X hX i)
      (safeInverseDen_abs_le hB) hR)
  unfold inverseTestWidth inverseWordWidth at hW
  omega

/-- Every safe cleared inner coordinate-row pair difference fits the common test width. -/
theorem inverseTest_innerPair_fits {B : ℕ → ℕ → ℤ} {d u v t q r e x W : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (X : ℕ → ℤ) (hX : ∀ j < d, |X j| ≤ (2 : ℤ) ^ x)
    (R E : ℤ) (hR : |R| ≤ (2 : ℤ) ^ r) (hE : |E| ≤ (2 : ℤ) ^ e)
    (hW : inverseTestWidth d u v t q r e x ≤ W) (i j : ℕ) :
    Fits W (|safeInverseMulVecNum B d D X i| + 2 * safeInverseRowSum B d D j * E -
      safeInverseDen B d * R) := by
  apply fits_of_abs_le_two_pow
    (abs_innerPairComparison_le (safeInverseMulVecNum_abs_le hB D hD X hX i)
      (safeInverseRowSum_abs_le hB D hD j) hE (safeInverseDen_abs_le hB) hR)
  unfold inverseTestWidth inverseWordWidth at hW
  omega

end LinearProgramming
