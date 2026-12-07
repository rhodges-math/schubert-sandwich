import SchubertSandwich.DyadicEvaluation.Rotations.FactorLoopData

/-!
# Integer bounds at the guarded product precision

The common product budget enlarges each factor's numerator and denominator budget by the
factorial-divisor width. These bounds apply uniformly to both factor kinds and adjoints.
-/

namespace DyadicEvaluation

/-- Every guarded integer matrix derivative factor fits the common product bit budget. -/
theorem rotationProductFactor_abs_bound (phase adjoint : Bool)
    (n active radial angular d K : ℕ) {p pθ : ℤ} {t tθ L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L)
    (hpθ : |pθ| ≤ (2 : ℤ) ^ L) (htθ : tθ ≤ 2 ^ L) (a : ℕ) :
    NatMatrixJetAbsBound (2 * n) d
      (rotationFactorNumerator phase adjoint n active radial angular p t pθ tθ
        (productPrecision a (2 * n) K)) ((2 : ℤ) ^ rotationProductBitBudget a L n K) :=
  (rotationFactorNumerator_abs_bound phase adjoint n active radial angular d hp ht hpθ htθ
    (productPrecision a (2 * n) K)).mono
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))

/-- The guarded factor denominator fits the same common product bit budget. -/
theorem rotationProductDenominator_abs_bound (phase : Bool) (n K : ℕ)
    {p : ℤ} {t tθ L : ℕ} (hp : |p| ≤ (2 : ℤ) ^ L)
    (ht : t ≤ 2 ^ L) (htθ : tθ ≤ 2 ^ L) (a : ℕ) :
    |rotationFactorDenominator phase p t tθ (productPrecision a (2 * n) K)| ≤
      (2 : ℤ) ^ rotationProductBitBudget a L n K :=
  (rotationFactorDenominator_abs_bound phase hp ht htθ
    (productPrecision a (2 * n) K)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))

end DyadicEvaluation
