import SchubertSandwich.PolynomialSystems.Elimination.MvPolynomialMagnitude
import SchubertSandwich.PolynomialSystems.Elimination.UnivariateMagnitude
import SchubertSandwich.PolynomialSystems.Elimination.SplitBlockPolynomial

/-! # Magnitude bounds for reindexing and separating the polynomial variables -/

namespace PolynomialSystems.MagnitudeMeasure

open MvPolynomial
variable {R K σ τ : Type*} [CommRing R] [CommRing K]

/-- A ring homomorphism controls a polynomial when it controls the original
coefficients and the images of the variables. -/
theorem weight_ringHom_le (D : MagnitudeMeasure R) (E : MagnitudeMeasure K)
    (f : MvPolynomial σ R →+* K) (p : MvPolynomial σ R) (C : ℕ)
    (hC : ∀ r, E.weight (f (MvPolynomial.C r)) ≤ D.weight r)
    (hPos : 1 ≤ C) (hX : ∀ j, E.weight (f (X j)) ≤ C) :
    E.weight (f p) ≤ (D.mvCoefficients σ).weight p * C ^ p.totalDegree := by
  have hF : eval₂Hom (f.comp MvPolynomial.C) (f ∘ X) = f := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [eval₂Hom_C]
      rfl
    · intro j
      rw [eval₂Hom_X']
      rfl
  rw [← hF]
  exact D.weight_eval₂_le E _ _ p C hC hPos hX

/-- Mapping coefficients gives a weight bound from the mapped coefficient weights. -/
theorem mvWeight_map_le (D : MagnitudeMeasure R) (E : MagnitudeMeasure K)
    (f : R →+* K) (hf : ∀ r, E.weight (f r) ≤ D.weight r) (p : MvPolynomial σ R) :
    (E.mvCoefficients σ).weight (map f p) ≤ (D.mvCoefficients σ).weight p := by
  have h := D.weight_ringHom_le (E.mvCoefficients σ) (map f) p 1 (fun r => by
    rw [map_C, E.mvWeight_C]
    exact hf r) le_rfl (fun j => by rw [map_X, E.mvWeight_X])
  simpa only [one_pow, Nat.mul_one] using h

/-- Renaming the variables does not increase total coefficient weight. -/
theorem mvWeight_rename_le (D : MagnitudeMeasure R) (f : σ → τ) (p : MvPolynomial σ R) :
    (D.mvCoefficients τ).weight (rename f p) ≤ (D.mvCoefficients σ).weight p := by
  have h := D.weight_ringHom_le (D.mvCoefficients τ) (rename f).toRingHom p 1 (fun r => by
    change (D.mvCoefficients τ).weight (rename f (C r)) ≤ D.weight r
    rw [rename_C, D.mvWeight_C]) le_rfl (fun j => by
    change (D.mvCoefficients τ).weight (rename f (X j)) ≤ 1
    rw [rename_X, D.mvWeight_X])
  change (D.mvCoefficients τ).weight ((rename f).toRingHom p) ≤ (D.mvCoefficients σ).weight p
  simpa only [one_pow, Nat.mul_one] using h

/-- The sum of coefficient weights is bounded under a splitting of the variables. -/
theorem splitBlockPolynomial_weight_le {a b w : ℕ} (D : MagnitudeMeasure R)
    (e : Fin w ≃ Fin a ⊕ Fin b) (p : MvPolynomial (Fin w) R) :
    ((D.mvCoefficients (Fin b)).mvCoefficients (Fin a)).weight (splitBlockPolynomial e p) ≤
      (D.mvCoefficients (Fin w)).weight p := by
  let V := D.mvCoefficients (Fin b)
  let E := V.mvCoefficients (Fin a)
  have h := D.weight_ringHom_le E (splitBlockPolynomial e) p 1 (fun r => by
    change E.weight (sumRingEquiv R _ _ (rename e (C r))) ≤ D.weight r
    rw [rename_C, sumRingEquiv_C, V.mvWeight_C, D.mvWeight_C]) le_rfl (fun j => by
    change E.weight (sumRingEquiv R _ _ (rename e (X j))) ≤ 1
    rw [rename_X]
    rcases e j with i | i
    · rw [sumRingEquiv_X_inl, V.mvWeight_X]
    · rw [sumRingEquiv_X_inr, V.mvWeight_C, D.mvWeight_X])
  simpa only [one_pow, Nat.mul_one] using h

end PolynomialSystems.MagnitudeMeasure
