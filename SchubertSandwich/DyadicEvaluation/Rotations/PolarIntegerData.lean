import SchubertSandwich.DyadicEvaluation.Rotations.PolarIntegerFactors
import SchubertSandwich.DyadicEvaluation.Rotations.PolarJets

/-!
# Common integer denominator for a polar rotation jet

The diagonal radial numerators are multiplied by the angular denominator. Off-diagonal integer
product arrays already have the product denominator, so all real and imaginary entries share
one denominator through derivative order two.
-/

namespace DyadicEvaluation

open RationalRotations

/-- The shared polar denominator is positive for defined radial and angular quotients. -/
theorem polarCommonDenominator_pos (p : ℤ) {t tθ : ℕ}
    (ht : 0 < t) (htθ : 0 < tθ) (a : ℕ) : 0 < polarCommonDenominator p t tθ a := by
  have ht0 : (t : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ht
  exact mul_pos (radialCommonDenominator_pos p ht0)
    (by exact_mod_cast angularDenominator_pos htθ (a + 6))

/-- Integer diagonal radial arrays rescaled to the common polar denominator. -/
def polarDiagonalNumeratorJet (p : ℤ) (t tθ a : ℕ) : SecondJet (Fin 2) ℤ :=
  (polarRadialNumeratorJet false p t).map fun n => n * (angularDenominator tθ (a + 6) : ℤ)

/-- Rescaling the diagonal integer array leaves the exact rational radial jet unchanged. -/
theorem polarDiagonalNumeratorJet_ratio (p : ℤ) {t tθ : ℕ}
    (ht : 0 < t) (htθ : 0 < tθ) (a : ℕ) :
    (polarDiagonalNumeratorJet p t tθ a).map
      (fun n => (n : ℚ) / (polarCommonDenominator p t tθ a : ℚ)) =
        polarRadialJet false ((p : ℚ) / t) := by
  have hd : (radialCommonDenominator p t : ℚ) ≠ 0 := by
    have ht0 : (t : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ht
    exact_mod_cast ne_of_gt (radialCommonDenominator_pos p ht0)
  have he : (angularDenominator tθ (a + 6) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (angularDenominator_pos htθ (a + 6))
  have hscale : (fun n : ℤ => ((n * (angularDenominator tθ (a + 6) : ℤ) : ℤ) : ℚ) /
      (polarCommonDenominator p t tθ a : ℚ)) =
        fun n : ℤ => (n : ℚ) / (radialCommonDenominator p t : ℚ) := by
    funext n
    push_cast [polarCommonDenominator]
    field_simp
  rw [polarDiagonalNumeratorJet, SecondJet.map_map, hscale]
  exact polarRadialNumeratorJet_div_denominator false p ht

/-- Common-denominator integer tables for the real or imaginary polar rotation entries. -/
def polarNumeratorJet (imag : Bool) (p : ℤ) (t : ℕ) (pθ : ℤ) (tθ a : ℕ) :
    Matrix (Fin 2) (Fin 2) (SecondJet (Fin 2) ℤ) :=
  if imag then
    !![⟨0, fun _ => 0, fun _ _ => 0⟩, polarProductNumeratorJet true p t pθ tθ a;
      polarProductNumeratorJet true p t pθ tθ a, ⟨0, fun _ => 0, fun _ _ => 0⟩]
  else
    !![polarDiagonalNumeratorJet p t tθ a,
        (polarProductNumeratorJet false p t pθ tθ a).map Neg.neg;
      polarProductNumeratorJet false p t pθ tθ a, polarDiagonalNumeratorJet p t tθ a]

/-- The integer table divided by its common denominator recovers every rational polar jet. -/
theorem polarNumeratorJet_div_denominator (imag : Bool) (p pθ : ℤ) {t tθ : ℕ}
    (ht : 0 < t) (htθ : 0 < tθ) (a : ℕ) (i j : Fin 2) :
    (polarNumeratorJet imag p t pθ tθ a i j).map
      (fun n => (n : ℚ) / (polarCommonDenominator p t tθ a : ℚ)) =
        if imag then polarImJet ((p : ℚ) / t) ((pθ : ℚ) / tθ) a i j
          else polarReJet ((p : ℚ) / t) ((pθ : ℚ) / tθ) a i j := by
  have hdiag := polarDiagonalNumeratorJet_ratio p ht htθ a
  have hcos := polarProductNumeratorJet_div_denominator false p pθ ht htθ a
  have hsin := polarProductNumeratorJet_div_denominator true p pθ ht htθ a
  have hneg : ((polarProductNumeratorJet false p t pθ tθ a).map Neg.neg).map
      (fun n => (n : ℚ) / (polarCommonDenominator p t tθ a : ℚ)) =
        (polarProductJet false ((p : ℚ) / t) ((pθ : ℚ) / tθ) a).map Neg.neg := by
    rw [← hcos]
    ext <;> simp only [SecondJet.map, Int.cast_neg, neg_div]
  have hzero : (⟨0, fun _ => 0, fun _ _ => 0⟩ : SecondJet (Fin 2) ℤ).map
      (fun n => (n : ℚ) / (polarCommonDenominator p t tθ a : ℚ)) =
        (⟨0, fun _ => 0, fun _ _ => 0⟩ : SecondJet (Fin 2) ℚ) := by
    ext <;> simp only [SecondJet.map, Int.cast_zero, zero_div]
  cases imag <;> fin_cases i <;> fin_cases j
  · exact hdiag
  · exact hneg
  · exact hcos
  · exact hdiag
  · exact hzero
  · exact hsin
  · exact hsin
  · exact hzero

end DyadicEvaluation
