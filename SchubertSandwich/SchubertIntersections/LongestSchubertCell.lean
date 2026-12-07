import SchubertSandwich.SchubertIntersections.GoodParameterDensity
import SchubertSandwich.SchubertIntersections.OppositeFlagPolynomial

/-! # The closure of the longest affine Schubert cell -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

attribute [local irreducible] matrixFlag schubertSet

/-- The closure of the longest affine Schubert cell is the whole flag variety. -/
theorem schubertSet_revPerm_eq_univ (n : ℕ) :
    schubertSet (Fin.revPerm : Equiv.Perm (Fin n)) = Set.univ := by
  let flagOfSecond := fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
      Matrix.GeneralLinearGroup (Fin n) ℂ =>
    matrixFlag gh.2.val ((Matrix.isUnit_iff_isUnit_det _).mp gh.2.isUnit)
  have hclosed : IsClosed (flagOfSecond ⁻¹' schubertSet Fin.revPerm) :=
    (isClosed_schubertSet _).preimage ((continuous_matrixFlag n).comp continuous_snd)
  have hsubset : polynomialParameterOpen (oppositeFlagPolynomial n) ⊆
      flagOfSecond ⁻¹' schubertSet Fin.revPerm := by
    intro gh hgh
    obtain ⟨coord, hcoord⟩ :=
      exists_cellFlag_revPerm_of_inBigCell ((oppositeFlagPolynomial_iff gh).mp hgh)
    change matrixFlag gh.2.val ((Matrix.isUnit_iff_isUnit_det _).mp gh.2.isUnit) ∈
      schubertSet Fin.revPerm
    rw [← hcoord]
    exact cellFlag_mem_schubertSet _ _
  apply Set.eq_univ_of_forall
  intro P
  obtain ⟨A, hA, rfl⟩ := exists_matrixFlag_eq P
  let a := Matrix.GeneralLinearGroup.mk'' A hA
  have hmem : (1, a) ∈ closure (polynomialParameterOpen (oppositeFlagPolynomial n)) :=
    dense_polynomialParameterOpen (oppositeFlagPolynomial_ne_zero n) (1, a)
  have hpoint : (1, a) ∈ flagOfSecond ⁻¹' schubertSet Fin.revPerm :=
    closure_minimal hsubset hclosed hmem
  exact hpoint

end SchubertIntersections
