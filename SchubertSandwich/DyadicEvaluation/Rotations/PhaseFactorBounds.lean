import SchubertSandwich.DyadicEvaluation.Rotations.PhaseFactorData

/-!
# Integer magnitude bounds for terminal phase factors

Diagonal insertion, the identity complement and realification preserve the angular numerator
budget. This common budget also contains the positive denominator of the factor.
-/

namespace DyadicEvaluation

open RationalRotations

/-- Every complex entry of a phase numerator factor has the unary angular bit budget. -/
theorem phaseFactorComplexNumerator_abs_bound (imag : Bool) (active angular : ℕ)
    {p : ℤ} {t L : ℕ} (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (a i j : ℕ) :
    JetAbsBound (phaseFactorComplexNumerator imag active angular p t a i j)
      ((2 : ℤ) ^ angularBitBudget a L) := by
  have hzero : (0 : ℤ) ≤ 2 ^ angularBitBudget a L := pow_nonneg (by norm_num) _
  have hden : |(angularDenominator t a : ℤ)| ≤ (2 : ℤ) ^ angularBitBudget a L := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast angularDenominator_le ht a
  unfold phaseFactorComplexNumerator
  split
  · exact globalAngularNumeratorJet_abs_bound imag hp ht a angular
  · refine ⟨?_, fun _ => ?_, fun _ _ => ?_⟩
    · change |(if imag then (0 : ℤ) else if i = j then
        (angularDenominator t a : ℤ) else 0)| ≤ _
      cases imag
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hij : i = j
        · simpa only [hij, ↓reduceIte] using hden
        · simpa only [hij, ↓reduceIte, abs_zero] using hzero
      · simpa only [↓reduceIte, abs_zero] using hzero
    · simpa only [abs_zero] using hzero
    · simpa only [abs_zero] using hzero

/-- Realification preserves the angular magnitude budget of every phase factor entry. -/
theorem phaseFactorRealNumerator_abs_bound (n active angular : ℕ)
    {p : ℤ} {t L : ℕ} (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (a i j : ℕ) :
    JetAbsBound (phaseFactorRealNumerator n active angular p t a i j)
      ((2 : ℤ) ^ angularBitBudget a L) := by
  unfold phaseFactorRealNumerator
  split_ifs
  · exact phaseFactorComplexNumerator_abs_bound false active angular hp ht a (i % n) (j % n)
  · exact (phaseFactorComplexNumerator_abs_bound true active angular hp ht a
      (i % n) (j % n)).neg
  · exact phaseFactorComplexNumerator_abs_bound true active angular hp ht a (i % n) (j % n)

/-- Every stored realified phase value and derivative fits one polynomial bit budget. -/
theorem phaseFactorNumerator_abs_bound (n active angular d : ℕ)
    {p : ℤ} {t L : ℕ} (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (a : ℕ) :
    NatMatrixJetAbsBound (2 * n) d (phaseFactorNumerator n active angular p t a)
      ((2 : ℤ) ^ angularBitBudget a L) := by
  intro i _ j _
  have h := phaseFactorRealNumerator_abs_bound n active angular hp ht a i j
  exact ⟨h.1, fun u _ => h.2.1 u, fun u _ v _ => h.2.2 u v⟩

end DyadicEvaluation
