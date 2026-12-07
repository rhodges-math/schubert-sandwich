import SchubertSandwich.SchubertIntersections.CriticalClosurePoints
import SchubertSandwich.SchubertIntersections.BoundaryNullity
import SchubertSandwich.SchubertIntersections.ForMathlib.PiVolume

/-!
# The closed null exceptional parameter locus

The exceptional locus is the union of the boundary images and the
proper image of the critical closure. Its matrix-entry point set is
null: outside boundaries its critical points have singular polynomial Jacobian.
-/

noncomputable section

namespace SchubertIntersections

open AlgebraicGeometry FlagVarieties Schubert MeasureTheory AlgebraicIncidence PolynomialSystems
open scoped Classical

/-- The algebraic exceptional locus of balanced three-Schubert incidence. -/
def exceptionalParameterLocus {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    Set (pairScheme ℂ n) :=
  boundaryParameterLocus u v w ∪ criticalParameterLocus u v w hbalanced

/-- The exceptional parameter locus is Zariski closed. -/
theorem isClosed_exceptionalParameterLocus {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    IsClosed (exceptionalParameterLocus u v w hbalanced) :=
  (isClosed_boundaryParameterLocus u v w).union (isClosed_criticalParameterLocus u v w hbalanced)

/-- Complex matrix pairs lying on the exceptional parameter locus. -/
def exceptionalParameters {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    Set (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :=
  {gh | pairPoint gh.1 gh.2 (IsLocalRing.closedPoint ℂ) ∈
    exceptionalParameterLocus u v w hbalanced}

/-- A complex exceptional pair is a boundary pair or a critical pair. -/
theorem mem_exceptionalParameters_iff {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    gh ∈ exceptionalParameters u v w hbalanced ↔
      gh ∈ boundaryParameters u v w ∨ gh ∈ criticalParameters u v w hbalanced := Iff.rfl

/-- Critical parameters outside the boundary image are null in matrix-entry coordinates. -/
theorem nonboundaryCriticalParameterEntries.volume_eq_zero {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    volume ((fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
      Matrix.GeneralLinearGroup (Fin n) ℂ => matrixPairEntries (gh.1.val, gh.2.val)) ''
        (criticalParameters u v w hbalanced \ boundaryParameters u v w)) = 0 := by
  let e := balancedIncidenceOutputEquiv u v w hbalanced
  let S := (fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
    Matrix.GeneralLinearGroup (Fin n) ℂ => matrixPairEntries (gh.1.val, gh.2.val)) ''
      (criticalParameters u v w hbalanced \ boundaryParameters u v w)
  have hsub : (fun x : MatrixPairIndex n → ℂ => x ∘ e) '' S ⊆
      systemEval (balancedIncidencePolynomials u v w hbalanced) ''
        {a | MvPolynomial.aeval a (incidenceJacobianPolynomial u v w hbalanced) = 0} := by
    rintro _ ⟨x, ⟨gh, ⟨hcrit, hfree⟩, rfl⟩, rfl⟩
    obtain ⟨c, hparameters, hJ⟩ :=
      exists_criticalCoordinates_on_critical u v w hbalanced hcrit hfree
    refine ⟨cellIncidenceAffineCoordinates c, hJ, ?_⟩
    rw [systemEval_balancedIncidencePolynomials,
      affineCellIncidenceParameters_left_inv, hparameters]
  have hzero := measure_mono_null hsub (volume_balancedIncidence_criticalValues u v w hbalanced)
  rw [volume_image_precomp_equiv e S] at hzero
  exact hzero

/-- The entire exceptional image is null in matrix-entry coordinates. -/
theorem volume_exceptionalParameterEntries {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    volume ((fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
      Matrix.GeneralLinearGroup (Fin n) ℂ => matrixPairEntries (gh.1.val, gh.2.val)) ''
        exceptionalParameters u v w hbalanced) = 0 := by
  apply measure_mono_null (t :=
    ((fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
      Matrix.GeneralLinearGroup (Fin n) ℂ => matrixPairEntries (gh.1.val, gh.2.val)) ''
        boundaryParameters u v w) ∪
    ((fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
      Matrix.GeneralLinearGroup (Fin n) ℂ => matrixPairEntries (gh.1.val, gh.2.val)) ''
        (criticalParameters u v w hbalanced \ boundaryParameters u v w)))
  · rintro _ ⟨gh, hgh, rfl⟩
    rcases (mem_exceptionalParameters_iff u v w hbalanced gh).mp hgh with hbound | hcrit
    · exact Or.inl ⟨gh, hbound, rfl⟩
    · by_cases hbound : gh ∈ boundaryParameters u v w
      · exact Or.inl ⟨gh, hbound, rfl⟩
      · exact Or.inr ⟨gh, ⟨hcrit, hbound⟩, rfl⟩
  · exact measure_union_null (volume_boundaryParameterEntries u v w hbalanced)
      (nonboundaryCriticalParameterEntries.volume_eq_zero u v w hbalanced)

end SchubertIntersections
