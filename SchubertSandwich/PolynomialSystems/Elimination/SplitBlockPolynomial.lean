import SchubertSandwich.PolynomialSystems.Elimination.SamplingBaseSpecialization

/-! # Separating base and fiber variables in a quantified block -/

namespace PolynomialSystems

open MvPolynomial

variable {R σ τ : Type*} [CommRing R]

private theorem totalDegree_ringHom_le {K : Type*} [CommRing K]
    (F : MvPolynomial σ R →+* MvPolynomial τ K)
    (hC : ∀ r, (F (C r)).totalDegree = 0) (hX : ∀ i, (F (X i)).totalDegree ≤ 1)
    (p : MvPolynomial σ R) : (F p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod]
  apply (totalDegree_mul _ _).trans
  rw [hC, Nat.zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply (Finset.sum_le_sum (fun i hi => ?_)).trans (le_totalDegree he)
  rw [map_pow]
  exact (totalDegree_pow _ _).trans (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (e i) (hX i))

variable {b n w : ℕ}

/-- Make the first part of the split the fiber variables and the second part the base. -/
noncomputable abbrev splitBlockPolynomial (e : Fin w ≃ Fin n ⊕ Fin b) :
    MvPolynomial (Fin w) R →+* MvPolynomial (Fin n) (MvPolynomial (Fin b) R) :=
  (sumRingEquiv R (Fin n) (Fin b)).toRingHom.comp (rename e).toRingHom

/-- Splitting the variables does not increase the degree in the fiber variables. -/
theorem splitBlockPolynomial_totalDegree_le (e : Fin w ≃ Fin n ⊕ Fin b)
    (p : MvPolynomial (Fin w) R) : (splitBlockPolynomial e p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_ringHom_le
  · intro r
    change (sumRingEquiv R (Fin n) (Fin b) (rename e (C r))).totalDegree = 0
    rw [rename_C, sumRingEquiv_C, totalDegree_C]
  · intro x
    change (sumRingEquiv R (Fin n) (Fin b) (rename e (X x))).totalDegree ≤ 1
    rw [rename_X]
    rcases e x with i | j
    · rw [sumRingEquiv_X_inl]
      by_cases h : Nontrivial R
      · let _ : Nontrivial R := h
        exact (totalDegree_X i).le
      · let _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp h
        rw [Subsingleton.elim (X i : MvPolynomial (Fin n) (MvPolynomial (Fin b) R)) 0,
          totalDegree_zero]
        exact Nat.zero_le _
    · rw [sumRingEquiv_X_inr, totalDegree_C]
      exact Nat.zero_le _

/-- Evaluating the split polynomial is evaluation of the original polynomial
at the bundled base and fiber coordinates. -/
theorem aeval_splitBlockPolynomial (e : Fin w ≃ Fin n ⊕ Fin b) (p : MvPolynomial (Fin w) ℤ)
    (x : Fin b → ℝ) (y : Fin n → ℝ) :
    aeval y (map (samplingBaseEval x) (splitBlockPolynomial e p)) =
      eval₂ (Int.castRingHom ℝ) (Sum.elim y x ∘ e) p := by
  let F := (aeval y : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℝ).toRingHom
  let G := F.comp ((map (samplingBaseEval x)).comp (splitBlockPolynomial e))
  have h : G = eval₂Hom (Int.castRingHom ℝ) (Sum.elim y x ∘ e) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change aeval y (map (samplingBaseEval x) (sumRingEquiv ℤ (Fin n) (Fin b) (rename e (C z))))
        = _
      rw [rename_C, sumRingEquiv_C, map_C, aeval_C, eval₂Hom_C]
      exact eval₂_C _ _ _
    · intro i
      change aeval y (map (samplingBaseEval x) (sumRingEquiv ℤ (Fin n) (Fin b) (rename e (X i))))
        = _
      rw [rename_X, eval₂Hom_X', Function.comp_apply]
      rcases e i with j | j
      · rw [sumRingEquiv_X_inl, map_X, aeval_X]
        rfl
      · rw [sumRingEquiv_X_inr, map_C, aeval_C]
        exact eval₂_X _ _ _
  exact DFunLike.congr_fun h p

end PolynomialSystems
