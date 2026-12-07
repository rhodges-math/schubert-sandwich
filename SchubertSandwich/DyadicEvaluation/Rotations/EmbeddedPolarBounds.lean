import SchubertSandwich.DyadicEvaluation.Rotations.EmbeddedPolarData
import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetBounds

/-!
# Integer bounds for embedded polar factors

Sparse coordinate insertion, the identity complement, and realification do not increase the
local polar numerator budget. Thus one polynomial bound covers every global derivative entry.
-/

namespace DyadicEvaluation

open RationalRotations

/-- Every real or imaginary embedded complex entry retains the common integer magnitude budget. -/
theorem embeddedPolarComplexNumerator_abs_bound (imag : Bool) (active radial angular : ℕ)
    {p pθ : ℤ} {t tθ L : ℕ} (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L)
    (hpθ : |pθ| ≤ (2 : ℤ) ^ L) (htθ : tθ ≤ 2 ^ L) (a i j : ℕ) :
    JetAbsBound (embeddedPolarComplexNumerator imag active radial angular p t pθ tθ a i j)
      ((2 : ℤ) ^ polarBitBudget a L) := by
  have hzero : (0 : ℤ) ≤ 2 ^ polarBitBudget a L := pow_nonneg (by norm_num) _
  have hden := polarCommonDenominator_abs_le hp ht htθ a
  unfold embeddedPolarComplexNumerator
  split
  · exact globalPolarNumeratorJet_abs_bound imag hp ht hpθ htθ a radial angular
      (polarLocalIndex active i) (polarLocalIndex active j)
  · refine ⟨?_, fun _ => ?_, fun _ _ => ?_⟩
    · change |(if imag then (0 : ℤ) else
        if i = j then polarCommonDenominator p t tθ a else 0)| ≤ _
      cases imag
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hij : i = j
        · simpa only [hij, ↓reduceIte] using hden
        · simpa only [hij, ↓reduceIte, abs_zero] using hzero
      · simpa only [↓reduceIte, abs_zero] using hzero
    · simpa only [abs_zero] using hzero
    · simpa only [abs_zero] using hzero

/-- Realification preserves the common integer numerator budget at every matrix entry. -/
theorem embeddedPolarRealNumerator_abs_bound (n active radial angular : ℕ)
    {p pθ : ℤ} {t tθ L : ℕ} (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L)
    (hpθ : |pθ| ≤ (2 : ℤ) ^ L) (htθ : tθ ≤ 2 ^ L) (a i j : ℕ) :
    JetAbsBound (embeddedPolarRealNumerator n active radial angular p t pθ tθ a i j)
      ((2 : ℤ) ^ polarBitBudget a L) := by
  unfold embeddedPolarRealNumerator
  split_ifs
  · exact embeddedPolarComplexNumerator_abs_bound false active radial angular
      hp ht hpθ htθ a (i % n) (j % n)
  · exact (embeddedPolarComplexNumerator_abs_bound true active radial angular
      hp ht hpθ htθ a (i % n) (j % n)).neg
  · exact embeddedPolarComplexNumerator_abs_bound true active radial angular
      hp ht hpθ htθ a (i % n) (j % n)

/-- Every global derivative entry of a realified polar factor has polynomial bit length. -/
theorem embeddedPolarNumerator_abs_bound (n active radial angular d : ℕ)
    {p pθ : ℤ} {t tθ L : ℕ} (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L)
    (hpθ : |pθ| ≤ (2 : ℤ) ^ L) (htθ : tθ ≤ 2 ^ L) (a : ℕ) :
    NatMatrixJetAbsBound (2 * n) d (embeddedPolarNumerator n active radial angular p t pθ tθ a)
      ((2 : ℤ) ^ polarBitBudget a L) := by
  intro i _ j _
  have h := embeddedPolarRealNumerator_abs_bound n active radial angular hp ht hpθ htθ a i j
  exact ⟨h.1, fun u _ => h.2.1 u, fun u _ v _ => h.2.2 u v⟩

end DyadicEvaluation
