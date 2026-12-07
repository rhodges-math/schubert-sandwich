import SchubertSandwich.DyadicEvaluation.Rotations.PolarIntegerData

/-!
# Polynomial integer budgets for polar rotation jets

Radial degree-six numerators and guarded angular numerators have polynomial binary length.
The product rule adds at most four products, so a fixed three-bit margin covers the common
denominator and every real and imaginary numerator through derivative order two.
-/

namespace DyadicEvaluation

open RationalRotations

private theorem lift_abs_bound {ι : Type*} {d : ι → ℤ} {a : SecondJet Unit ℤ} {M : ℤ}
    (hd : ∀ i, |d i| ≤ 1) (ha : JetAbsBound a M) : JetAbsBound (liftUnaryJet d a) M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans ha.1
  refine ⟨ha.1, fun i => ?_, fun i j => ?_⟩
  · change |a.first () * d i| ≤ M
    rw [abs_mul]
    exact (mul_le_mul (ha.2.1 ()) (hd i) (abs_nonneg _) hM).trans_eq (mul_one M)
  · change |a.second () () * d i * d j| ≤ M
    rw [abs_mul, abs_mul]
    have h := mul_le_mul (ha.2.2 () ()) (hd i) (abs_nonneg _) hM
    rw [mul_one] at h
    exact (mul_le_mul h (hd j) (abs_nonneg _) hM).trans_eq (mul_one M)

/-- Lifted radial numerator arrays retain the radial polynomial binary budget. -/
theorem polarRadialNumeratorJet_abs_bound (isU : Bool) {p : ℤ} {t L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) :
    JetAbsBound (polarRadialNumeratorJet isU p t) ((2 : ℤ) ^ (64 * (L + 1) ^ 2)) := by
  have ht' : |(t : ℤ)| ≤ (2 : ℤ) ^ L := by
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
    exact_mod_cast ht
  apply lift_abs_bound _ (radialNumeratorJet_abs_le_two_pow isU hp ht')
  intro i
  simp only [polarRadialCoeff]
  split_ifs <;> norm_num

/-- Lifted angular numerator arrays retain the angular polynomial binary budget. -/
theorem polarAngularNumeratorJet_abs_bound (isSin : Bool) {p : ℤ} {t L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (a : ℕ) :
    JetAbsBound (polarAngularNumeratorJet isSin p t a) ((2 : ℤ) ^ angularBitBudget a L) := by
  apply lift_abs_bound _ (angularNumeratorJet_abs_le isSin hp ht a)
  intro i
  simp only [polarAngularCoeff]
  split_ifs <;> norm_num

/-- A polynomial bit budget shared by the polar denominator and every derivative numerator. -/
def polarBitBudget (a L : ℕ) : ℕ := 64 * (L + 1) ^ 2 + angularBitBudget (a + 6) L + 3

/-- The common polar denominator has polynomial binary length. -/
theorem polarCommonDenominator_abs_le {p : ℤ} {t tθ L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (htθ : tθ ≤ 2 ^ L) (a : ℕ) :
    |polarCommonDenominator p t tθ a| ≤ (2 : ℤ) ^ polarBitBudget a L := by
  have ht' : |(t : ℤ)| ≤ (2 : ℤ) ^ L := by
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
    exact_mod_cast ht
  have hR := radialCommonDenominator_abs_le_two_pow hp ht'
  have hA : |(angularDenominator tθ (a + 6) : ℤ)| ≤
      (2 : ℤ) ^ angularBitBudget (a + 6) L := by
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
    exact_mod_cast angularDenominator_le htθ (a + 6)
  calc
    _ = |radialCommonDenominator p t| * |(angularDenominator tθ (a + 6) : ℤ)| := abs_mul _ _
    _ ≤ (2 : ℤ) ^ (64 * (L + 1) ^ 2) * 2 ^ angularBitBudget (a + 6) L :=
      mul_le_mul hR hA (abs_nonneg _) (pow_nonneg (by norm_num) _)
    _ = 2 ^ (64 * (L + 1) ^ 2 + angularBitBudget (a + 6) L) := by rw [pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold polarBitBudget; omega)

/-- Every integer polar derivative-table numerator has polynomial binary length. -/
theorem polarNumeratorJet_abs_bound (imag : Bool) {p pθ : ℤ} {t tθ L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L)
    (hpθ : |pθ| ≤ (2 : ℤ) ^ L) (htθ : tθ ≤ 2 ^ L) (a : ℕ) (i j : Fin 2) :
    JetAbsBound (polarNumeratorJet imag p t pθ tθ a i j) ((2 : ℤ) ^ polarBitBudget a L) := by
  have hR := polarRadialNumeratorJet_abs_bound false hp ht
  have hU := polarRadialNumeratorJet_abs_bound true hp ht
  have hC := polarAngularNumeratorJet_abs_bound false hpθ htθ (a + 6)
  have hS := polarAngularNumeratorJet_abs_bound true hpθ htθ (a + 6)
  have hA : |(angularDenominator tθ (a + 6) : ℤ)| ≤
      (2 : ℤ) ^ angularBitBudget (a + 6) L := by
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
    exact_mod_cast angularDenominator_le htθ (a + 6)
  have hproduct : 4 * (2 : ℤ) ^ (64 * (L + 1) ^ 2) *
      2 ^ angularBitBudget (a + 6) L ≤ 2 ^ polarBitBudget a L := by
    have heq : 4 * (2 : ℤ) ^ (64 * (L + 1) ^ 2) * 2 ^ angularBitBudget (a + 6) L =
        2 ^ (2 + 64 * (L + 1) ^ 2 + angularBitBudget (a + 6) L) := by
      rw [pow_add, pow_add, show (2 : ℤ) ^ 2 = 4 by norm_num]
    have hexp : 2 + 64 * (L + 1) ^ 2 + angularBitBudget (a + 6) L ≤ polarBitBudget a L := by
      unfold polarBitBudget
      omega
    exact heq.le.trans (pow_le_pow_right₀ (by norm_num) hexp)
  have hdiag : JetAbsBound (polarDiagonalNumeratorJet p t tθ a)
      ((2 : ℤ) ^ polarBitBudget a L) := by
    apply (hR.mul_const hA).mono
    refine le_trans ?_ hproduct
    nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ (64 * (L + 1) ^ 2))
      (by positivity : (0 : ℤ) ≤ 2 ^ angularBitBudget (a + 6) L)]
  have hcos : JetAbsBound (polarProductNumeratorJet false p t pθ tθ a)
      ((2 : ℤ) ^ polarBitBudget a L) := (hU.mul hC).mono hproduct
  have hsin : JetAbsBound (polarProductNumeratorJet true p t pθ tθ a)
      ((2 : ℤ) ^ polarBitBudget a L) := (hU.mul hS).mono hproduct
  have hzero : JetAbsBound (⟨0, fun _ => 0, fun _ _ => 0⟩ : SecondJet (Fin 2) ℤ)
      ((2 : ℤ) ^ polarBitBudget a L) :=
    ⟨by positivity, fun _ => by positivity, fun _ _ => by positivity⟩
  cases imag <;> fin_cases i <;> fin_cases j
  · exact hdiag
  · exact hcos.neg
  · exact hcos
  · exact hdiag
  · exact hzero
  · exact hsin
  · exact hsin
  · exact hzero

end DyadicEvaluation
