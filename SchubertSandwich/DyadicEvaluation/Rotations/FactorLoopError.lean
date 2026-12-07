import SchubertSandwich.DyadicEvaluation.Rotations.FactorLoopBounds

/-!
# Certified dyadic rounding of concrete factor products

Positive rational denominators identify each integer factor with its rational approximation
table. Exact matrix product accumulation and signed division therefore leave less than one
final dyadic unit of error in every selected value or derivative entry.
-/

namespace DyadicEvaluation

open Encodings

/-- Decoding a product output gives its integer numerator over the shared dyadic denominator. -/
theorem rotationProductWords_value (n d K q a L : ℕ)
    (phase adjoint : ℕ → Bool) (active radial angular : ℕ → ℕ)
    (p : ℕ → ℤ) (t : ℕ → ℕ) (pθ : ℕ → ℤ) (tθ : ℕ → ℕ)
    (hfits : ∀ i < K, |p i| ≤ (2 : ℤ) ^ L ∧ t i ≤ 2 ^ L ∧
      |pθ i| ≤ (2 : ℤ) ^ L ∧ tθ i ≤ 2 ^ L) (hq : q < natJetStateLength (2 * n) d) :
    rationalWordValue (rotationProductWidth a L n K)
      (rotationProductWords n d K q a L phase adjoint active radial angular p t pθ tθ) =
      (rotationProductNumerator n d K q a phase adjoint active radial angular p t pθ tθ : ℚ) /
        (2 : ℚ) ^ (a + 1) := by
  have hnum : ∀ i < K, NatMatrixJetAbsBound (2 * n) d
      (rotationFactorNumerator (phase i) (adjoint i) n (active i) (radial i) (angular i)
        (p i) (t i) (pθ i) (tθ i) (productPrecision a (2 * n) K))
      ((2 : ℤ) ^ rotationProductBitBudget a L n K) := by
    intro i hi
    obtain ⟨hpi, hti, hpθi, htθi⟩ := hfits i hi
    exact rotationProductFactor_abs_bound (phase i) (adjoint i) n (active i)
      (radial i) (angular i) d K hpi hti hpθi htθi a
  exact dyadicWords_value
    (natJetLoopEntry_abs_le (2 * n) d (rotationProductBitBudget a L n K) K _ hnum hq)
    _ (a + 1)

/-- A concrete mixed factor product output has a strict binary rounding bound. -/
theorem rotationProductWords_rational_error (n d K q a L : ℕ)
    (phase adjoint : ℕ → Bool) (active radial angular : ℕ → ℕ)
    (p : ℕ → ℤ) (t : ℕ → ℕ) (pθ : ℕ → ℤ) (tθ : ℕ → ℕ)
    (hfits : ∀ i < K, |p i| ≤ (2 : ℤ) ^ L ∧ t i ≤ 2 ^ L ∧
      |pθ i| ≤ (2 : ℤ) ^ L ∧ tθ i ≤ 2 ^ L)
    (hpos : ∀ i < K, 0 < t i ∧ 0 < tθ i) (hq : q < natJetStateLength (2 * n) d) :
    |(rationalWordValue (rotationProductWidth a L n K)
      (rotationProductWords n d K q a L phase adjoint active radial angular p t pθ tθ) : ℝ) -
      (natJetEntry (2 * n) d (natMatrixJetLoop (2 * n)
        (fun i => rotationFactorJet (phase i) (adjoint i) n (active i) (radial i) (angular i)
          ((p i : ℚ) / t i) ((pθ i : ℚ) / tθ i) (productPrecision a (2 * n) K)) K) q : ℚ)| <
      (1 / 2 : ℝ) ^ (a + 1) := by
  let A := productPrecision a (2 * n) K
  let factors := fun i => rotationFactorNumerator (phase i) (adjoint i) n
    (active i) (radial i) (angular i) (p i) (t i) (pθ i) (tθ i) A
  let den := fun i => rotationFactorDenominator (phase i) (p i) (t i) (tθ i) A
  have hnum : ∀ i < K, NatMatrixJetAbsBound (2 * n) d (factors i)
      ((2 : ℤ) ^ rotationProductBitBudget a L n K) := by
    intro i hi
    obtain ⟨hpi, hti, hpθi, htθi⟩ := hfits i hi
    exact rotationProductFactor_abs_bound (phase i) (adjoint i) n (active i)
      (radial i) (angular i) d K hpi hti hpθi htθi a
  have hden : ∀ i < K, 0 < den i := by
    intro i hi
    exact rotationFactorDenominator_pos (phase i) (p i) (hpos i hi).1 (hpos i hi).2 A
  have h := natJetLoopDyadicWords_error (2 * n) d (rotationProductBitBudget a L n K) K
    (a + 1) factors den hnum hden hq
  have hloop := natMatrixJetLoop_congr (2 * n) K (fun i hi =>
    rotationFactorNumerator_quotient (phase i) (adjoint i) n (active i) (radial i) (angular i)
      (p i) (pθ i) (hpos i hi).1 (hpos i hi).2 A)
  rw [hloop] at h
  exact h

end DyadicEvaluation
