import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.FlattenFeasibilityLine
import SchubertSandwich.PolynomialSystems.Elimination.SplitBlockPolynomial

/-! # Lifting a split polynomial in the fiber coordinates -/

namespace PolynomialSystems

open MvPolynomial

variable {n b w : ℕ} {ι : Type*}

/-- In the flat polynomial bank the original fiber variables precede the base variables. -/
theorem flattenFiber_splitBlockPolynomial (e : Fin w ≃ Fin n ⊕ Fin b) (p : MvPolynomial (Fin w) ℤ) :
    flattenFiber n b (splitBlockPolynomial e p) = rename (finSumFinEquiv ∘ e) p := by
  rw [flattenFiber, splitBlockPolynomial, RingHom.comp_apply, RingHom.comp_apply]
  change rename finSumFinEquiv ((sumRingEquiv ℤ (Fin n) (Fin b)).symm
    (sumRingEquiv ℤ (Fin n) (Fin b) (rename e p))) = _
  rw [RingEquiv.symm_apply_apply, rename_rename]

/-- Flattening a spatial variable preserves it in the initial spatial coordinates. -/
theorem flattenFiber_X (i : Fin n) :
    flattenFiber n b (X i) = X (i.castAdd b) := by
  change rename finSumFinEquiv ((sumRingEquiv ℤ (Fin n) (Fin b)).symm (X i)) = _
  rw [sumRingEquiv_symm_X, rename_X]
  rfl

/-- An integer constant remains constant after flattening the coefficient polynomial. -/
theorem flattenFiber_C_C (r : ℤ) :
    flattenFiber n b (C (C r)) = C r := by
  change rename finSumFinEquiv ((sumRingEquiv ℤ (Fin n) (Fin b)).symm (C (C r))) = _
  rw [sumRingEquiv_symm_C_C, rename_C]

private theorem flattenFiber_rename_succ (p : MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) :
    flattenFiber (n + 1) b (rename Fin.succ p) =
      rename (fun j : Fin (n + b) => j.succ.cast (by omega : n + b + 1 = n + 1 + b))
        (flattenFiber n b p) := by
  let L := sumRingEquiv ℤ (Fin n) (Fin b)
  let R := sumRingEquiv ℤ (Fin (n + 1)) (Fin b)
  let σ (j : Fin (n + b)) := j.succ.cast (by omega : n + b + 1 = n + 1 + b)
  let F := ((flattenFiber (n + 1) b).comp (rename Fin.succ).toRingHom).comp L.toRingHom
  let G := ((rename σ).toRingHom.comp (flattenFiber n b)).comp L.toRingHom
  have h : F = G := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change flattenFiber (n + 1) b (rename Fin.succ (L (C z))) =
        rename σ (flattenFiber n b (L (C z)))
      rw [sumRingEquiv_C, rename_C, flattenFiber_C_C, flattenFiber_C_C, rename_C]
    · intro j
      change flattenFiber (n + 1) b (rename Fin.succ (L (X j))) =
        rename σ (flattenFiber n b (L (X j)))
      rcases j with j | j
      · rw [sumRingEquiv_X_inl, rename_X, flattenFiber_X, flattenFiber_X, rename_X]
        rfl
      · rw [sumRingEquiv_X_inr, rename_C]
        change rename finSumFinEquiv (R.symm (C (X j))) =
          rename σ (rename finSumFinEquiv (L.symm (C (X j))))
        rw [sumRingEquiv_symm_C_X, sumRingEquiv_symm_C_X, rename_X, rename_X, rename_X]
        congr 1
        apply Fin.ext
        change n + 1 + j.val = n + j.val + 1
        omega
  have he := DFunLike.congr_fun h (L.symm p)
  change flattenFiber (n + 1) b (rename Fin.succ (L (L.symm p))) =
    rename σ (flattenFiber n b (L (L.symm p))) at he
  simpa only [RingEquiv.apply_symm_apply] using he

private theorem renameLiftedSignTest {K : Type*} [CommRing K]
    (g : ι → MvPolynomial (Fin n) K) (test : LiftedSignTest ι) :
    finiteLiftedSignTest g test =
      let q := fun i => rename Fin.succ (g i)
      let f := match test.1 with
        | none => X 0 - 1
        | some (j, i) => if j = 0 then q i
          else if j = 1 then X 0 * q i - 1 else X 0 * q i + 1
      if test.2 then -f else f := by
  rcases test with ⟨_ | ⟨j, i⟩, s⟩
  · cases s <;> simp [finiteLiftedSignTest, liftedSignTest, liftCoordinateEquiv, rename_X]
  · have h10 : (1 : Fin 3) ≠ 0 := by decide
    by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;> cases s <;>
      simp [finiteLiftedSignTest, liftedSignTest, h0, h1, h10, liftCoordinateEquiv,
        rename_X] <;> rfl

/-- The new lift variable stays at the front of the fiber after flattening the coefficient ring. -/
theorem flattenFiber_finiteLiftedSignTest
    (g : ι → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (test : LiftedSignTest ι) :
    flattenFiber (n + 1) b (finiteLiftedSignTest g test) =
      rename (fun j : Fin (n + b + 1) => j.cast (by omega : n + b + 1 = n + 1 + b))
        (finiteLiftedSignTest (fun i => flattenFiber n b (g i)) test) := by
  rw [renameLiftedSignTest, renameLiftedSignTest]
  have hX : flattenFiber (n + 1) b (X 0) =
      rename (fun j : Fin (n + b + 1) => j.cast (by omega : n + b + 1 = n + 1 + b)) (X 0) := by
    rw [flattenFiber_X, rename_X]
    congr 1
  have hr (i : ι) : flattenFiber (n + 1) b (rename Fin.succ (g i)) =
      rename (fun j : Fin (n + b + 1) => j.cast (by omega : n + b + 1 = n + 1 + b))
        (rename Fin.succ (flattenFiber n b (g i))) := by
    rw [rename_rename]
    exact flattenFiber_rename_succ (g i)
  cases test with
  | mk tag s =>
    cases tag with
    | none => cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_neg, map_sub,
      map_one, hX]
    | some tag =>
      obtain ⟨j, i⟩ := tag
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;> cases s <;>
        simp [h0, h1, h10, hX, hr]

end PolynomialSystems
