import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.FlattenResultant
import SchubertSandwich.PolynomialSystems.Elimination.SymbolicResultant

/-! # The symbolic affine resultant over the flattened parameter ring -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [CommRing K] {n b : ℕ}

private theorem sumRingEquiv_symm_C {σ τ : Type*} (p : MvPolynomial τ K) :
    (sumRingEquiv K σ τ).symm (C p) = rename Sum.inr p := by
  let f := (sumRingEquiv K σ τ).symm.toRingHom.comp C
  have h : f = (rename Sum.inr).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (sumRingEquiv K σ τ).symm (C (C r)) = rename Sum.inr (C r)
      rw [sumRingEquiv_symm_C_C, rename_C]
    · intro j
      change (sumRingEquiv K σ τ).symm (C (X j)) = rename Sum.inr (X j)
      rw [sumRingEquiv_symm_C_X, rename_X]
  exact DFunLike.congr_fun h p

/-- Embed the deformation and base parameters beyond the symbolic linear form. -/
noncomputable def resultantParameterEmbedding (n b : ℕ) :
    Polynomial (Polynomial (MvPolynomial (Fin b) K)) →+*
      MvPolynomial (Fin (n + 1 + (b + 2))) K :=
  (rename (resultantVariableOrder n b ∘ Sum.inr)).toRingHom.comp (flattenParameterPair b)

/-- Flattening a polynomial constant in the resultant variables applies the parameter embedding to
its coefficient. -/
theorem flattenResultant_C (p : Polynomial (Polynomial (MvPolynomial (Fin b) K))) :
    flattenResultant n b (C p) = resultantParameterEmbedding n b p := by
  change rename (resultantVariableOrder n b)
    ((sumRingEquiv K (Option (Fin n)) (Fin (b + 2))).symm
      (map (flattenParameterPair b) (C p))) = _
  rw [map_C, sumRingEquiv_symm_C, rename_rename]
  rfl

private theorem flattenResultant_apply_explicit
    (p : MvPolynomial (Option (Fin n)) (Polynomial (Polynomial (MvPolynomial (Fin b) K)))) :
    flattenResultant n b p =
      rename (resultantVariableOrder n b) ((sumRingEquiv K (Option (Fin n)) (Fin (b + 2))).symm
        (map (flattenParameterPair (R := K) b) p)) := rfl

/-- Flattening a resultant variable sends it to its coordinate in the combined variable order. -/
theorem flattenResultant_X (j : Option (Fin n)) :
    flattenResultant (R := K) n b (X j) = X (resultantVariableOrder n b (.inl j)) := by
  rw [flattenResultant_apply_explicit]
  rw [MvPolynomial.map_X]
  rw [sumRingEquiv_symm_X, rename_X]

end PolynomialSystems
