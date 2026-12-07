import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.FlattenStationarity
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.DeformBank.Polynomial

/-! # The flattened feasibility line in fiber-first and base-last order -/

namespace PolynomialSystems

open MvPolynomial

variable {n b : ℕ}

/-- Assemble the fiber coordinates followed by the coefficient coordinates. -/
noncomputable def flattenFiber (n b : ℕ) :
    MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ) →+* MvPolynomial (Fin (n + b)) ℤ :=
  (rename finSumFinEquiv).toRingHom.comp (sumRingEquiv ℤ (Fin n) (Fin b)).symm.toRingHom

private theorem inverseFinSucc_C (p : MvPolynomial (Fin b) ℤ) :
    (MvPolynomial.finSuccEquiv ℤ b).symm (Polynomial.C p) = rename Fin.succ p := by
  let E := MvPolynomial.finSuccEquiv ℤ b
  suffices E.toRingHom.comp (rename Fin.succ).toRingHom = Polynomial.C by
    apply E.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (DFunLike.congr_fun this p).symm
  apply MvPolynomial.ringHom_ext
  · intro z
    change E (rename Fin.succ (C z)) = Polynomial.C (C z)
    rw [rename_C, MvPolynomial.finSuccEquiv_apply, eval₂Hom_C]
    rfl
  · intro j
    change E (rename Fin.succ (X j)) = Polynomial.C (X j)
    rw [rename_X, finSuccEquiv_X_succ]

private theorem inverseFinSucc_X (b : ℕ) :
    (MvPolynomial.finSuccEquiv ℤ b).symm Polynomial.X = X 0 := by
  apply (MvPolynomial.finSuccEquiv ℤ b).injective
  rw [AlgEquiv.apply_symm_apply, finSuccEquiv_X_zero]

/-- The constant line is the flattened fiber polynomial shifted by one variable. -/
theorem flattenStationarity_map_C (p : MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) :
    flattenStationarity n b (map Polynomial.C p) = rename Fin.succ (flattenFiber n b p) := by
  let E := sumRingEquiv ℤ (Fin n) (Fin b)
  let F := ((flattenStationarity n b).comp (map Polynomial.C)).comp E.toRingHom
  let G := (rename (R := ℤ) fun i : Fin n ⊕ Fin b => (finSumFinEquiv i).succ).toRingHom
  have h : F = G := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change flattenStationarity n b (map Polynomial.C (E (C r))) = rename _ (C r)
      rw [sumRingEquiv_C, map_C, rename_C]
      change rename (stationarityVariableOrder n b) ((sumRingEquiv ℤ (Fin n) (Fin (b + 1))).symm
        (map (MvPolynomial.finSuccEquiv ℤ b).symm.toRingHom (C (Polynomial.C (C r))))) = C r
      rw [map_C]
      change rename (stationarityVariableOrder n b) ((sumRingEquiv ℤ (Fin n) (Fin (b + 1))).symm
        (C ((MvPolynomial.finSuccEquiv ℤ b).symm (Polynomial.C (C r))))) = C r
      rw [inverseFinSucc_C, rename_C, sumRingEquiv_symm_C_C, rename_C]
    · intro i
      change flattenStationarity n b (map Polynomial.C (E (X i))) = rename _ (X i)
      rw [rename_X]
      rcases i with j | j
      · rw [sumRingEquiv_X_inl, map_X]
        change rename (stationarityVariableOrder n b)
          ((sumRingEquiv ℤ (Fin n) (Fin (b + 1))).symm
            (map (MvPolynomial.finSuccEquiv ℤ b).symm.toRingHom (X j))) = _
        rw [map_X, sumRingEquiv_symm_X, rename_X]
        rfl
      · rw [sumRingEquiv_X_inr, map_C]
        change rename (stationarityVariableOrder n b)
          ((sumRingEquiv ℤ (Fin n) (Fin (b + 1))).symm
            (map (MvPolynomial.finSuccEquiv ℤ b).symm.toRingHom (C (Polynomial.C (X j))))) = _
        rw [map_C]
        change rename (stationarityVariableOrder n b) ((sumRingEquiv ℤ (Fin n) (Fin (b + 1))).symm
          (C ((MvPolynomial.finSuccEquiv ℤ b).symm (Polynomial.C (X j))))) = _
        rw [inverseFinSucc_C, rename_X, sumRingEquiv_symm_C_X, rename_X]
        rfl
  have hp := DFunLike.congr_fun h (E.symm p)
  change flattenStationarity n b (map Polynomial.C (E (E.symm p))) =
    rename (fun i : Fin n ⊕ Fin b => (finSumFinEquiv i).succ) (E.symm p) at hp
  rw [RingEquiv.apply_symm_apply] at hp
  rw [flattenFiber]
  change _ = rename Fin.succ (rename finSumFinEquiv (E.symm p))
  rwa [rename_rename]

private theorem flattenStationarity_X (n b : ℕ) :
    flattenStationarity (K := ℤ) n b (C Polynomial.X) = X 0 := by
  change rename (stationarityVariableOrder n b)
    ((sumRingEquiv ℤ (Fin n) (Fin (b + 1))).symm
      (map (MvPolynomial.finSuccEquiv ℤ b).symm.toRingHom (C Polynomial.X))) = X 0
  rw [map_C]
  change rename (stationarityVariableOrder n b)
    ((sumRingEquiv ℤ (Fin n) (Fin (b + 1))).symm (C ((MvPolynomial.finSuccEquiv ℤ b).symm
      Polynomial.X))) = X 0
  rw [inverseFinSucc_X, sumRingEquiv_symm_C_X, rename_X]
  rfl

/-- The circuit and the nested-ring line use identical polynomial coefficients. -/
theorem flattenStationarity_polynomialLine (p r : MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) :
    flattenStationarity n b (polynomialLine p r) =
      flatPolynomialLine (flattenFiber n b p) (flattenFiber n b r) := by
  rw [polynomialLine, map_add, map_mul, map_sub, flattenStationarity_X,
    flattenStationarity_map_C, flattenStationarity_map_C]
  simp only [flatPolynomialLine, map_add, map_mul, map_sub]
  unfold flattenUnivariate
  change _ = (MvPolynomial.finSuccEquiv ℤ _).symm (Polynomial.C (flattenFiber n b p)) +
    ((MvPolynomial.finSuccEquiv ℤ _).symm (Polynomial.C (flattenFiber n b r)) -
      (MvPolynomial.finSuccEquiv ℤ _).symm (Polynomial.C (flattenFiber n b p))) *
        (MvPolynomial.finSuccEquiv ℤ _).symm Polynomial.X
  rw [inverseFinSucc_C, inverseFinSucc_C, inverseFinSucc_X, mul_comm]

end PolynomialSystems
