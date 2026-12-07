import SchubertSandwich.SchubertIntersections.PrincipalGoodParameters
import SchubertSandwich.SchubertIntersections.OppositeCellTransport
import SchubertSandwich.FlagVarieties.Charts.BigCellFunction

/-! # The principal open of opposite flags -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties
open scoped BigOperators

private def genericSecondMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndex n) ℂ) :=
  fun i j => MvPolynomial.X (Sum.inr (i, j))

/-- Nonvanishing of the initial minors of the reverse pivot chart. -/
def oppositeFlagPolynomial (n : ℕ) : MvPolynomial (MatrixPairIndex n) ℂ :=
  ∏ j : Fin (n + 1), (bigCellBlock Fin.revPerm j.val (genericSecondMatrix n)).det

private theorem eval_oppositeFlagPolynomial {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial.aeval (matrixPairEntries M) (oppositeFlagPolynomial n) =
      ∏ j : Fin (n + 1), (bigCellBlock Fin.revPerm j.val M.2).det := by
  rw [oppositeFlagPolynomial, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  let ev : MvPolynomial (MatrixPairIndex n) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (matrixPairEntries M)
  have hmap : (genericSecondMatrix n).map ev.toRingHom = M.2 := by
    ext r c
    change MvPolynomial.aeval (matrixPairEntries M) (MvPolynomial.X (Sum.inr (r, c))) = _
    rw [MvPolynomial.aeval_X]
    rfl
  change ev ((bigCellBlock Fin.revPerm j.val (genericSecondMatrix n)).det) = _
  rw [← AlgHom.coe_toRingHom, ← det_map_ringHom, bigCellBlock_map]
  change (bigCellBlock Fin.revPerm j.val ((genericSecondMatrix n).map ev.toRingHom)).det = _
  rw [hmap]

/-- The reverse pivot polynomial detects exactly the longest pivot chart. -/
theorem oppositeFlagPolynomial_iff {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    gh ∈ polynomialParameterOpen (oppositeFlagPolynomial n) ↔
      InBigCell Fin.revPerm
        (matrixFlag gh.2.val ((Matrix.isUnit_iff_isUnit_det _).mp gh.2.isUnit)) := by
  change MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val))
    (oppositeFlagPolynomial n) ≠ 0 ↔ _
  rw [← isUnit_iff_ne_zero, eval_oppositeFlagPolynomial, IsUnit.prod_univ_iff,
    inBigCell_matrixFlag_iff]

/-- The polynomial is nonzero, as verified at the reversal permutation frame. -/
theorem oppositeFlagPolynomial_ne_zero (n : ℕ) : oppositeFlagPolynomial n ≠ 0 := by
  have hunit : IsLowerUnitriangular (1 : Matrix (Fin n) (Fin n) ℂ) := by
    refine ⟨?_, fun i => Matrix.one_apply_eq i⟩
    intro i j h
    exact Matrix.one_apply_ne h.ne.symm
  let J := permMatrixUnit (R := ℂ) (Fin.revPerm : Equiv.Perm (Fin n))
  have hflag : InBigCell Fin.revPerm (matrixFlag J.val
      ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit)) := by
    have hf := inBigCell_matrixFlag_perm_mul (Fin.revPerm : Equiv.Perm (Fin n)) hunit
    have heq : matrixFlag (J.val * 1) (isUnit_det_perm_mul Fin.revPerm hunit) =
        matrixFlag J.val ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit) :=
      matrixFlag_congr' (Matrix.mul_one _)
    exact heq ▸ hf
  have hm := (oppositeFlagPolynomial_iff (1, J)).mpr hflag
  intro hz
  change MvPolynomial.aeval (matrixPairEntries ((1 : Matrix (Fin n) (Fin n) ℂ), J.val))
    (oppositeFlagPolynomial n) ≠ 0 at hm
  rw [hz, map_zero] at hm
  exact hm rfl

/-- Any generic principal open contains a pair in which the third flag is opposite
to the reference flag. -/
theorem exists_opposite_flag_in_parameterOpen {n : ℕ} {p : MvPolynomial (MatrixPairIndex n) ℂ}
    (hp : p ≠ 0) :
    ∃ gh ∈ polynomialParameterOpen p,
      InBigCell Fin.revPerm
        (matrixFlag gh.2.val ((Matrix.isUnit_iff_isUnit_det _).mp gh.2.isUnit)) := by
  have hne := mul_ne_zero hp (oppositeFlagPolynomial_ne_zero n)
  obtain ⟨gh, hgh⟩ := (isPathConnected_polynomialParameterOpen hne).nonempty
  change MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val))
    (p * oppositeFlagPolynomial n) ≠ 0 at hgh
  rw [map_mul] at hgh
  exact ⟨gh, (mul_ne_zero_iff.mp hgh).1, (oppositeFlagPolynomial_iff gh).mp
    (mul_ne_zero_iff.mp hgh).2⟩

end SchubertIntersections
