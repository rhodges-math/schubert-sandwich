import SchubertSandwich.SchubertIntersections.ExceptionalParameters
import SchubertSandwich.SchubertIntersections.MatrixPairCoordinates

/-!
# Nonempty complement of the exceptional locus

The invertible matrix pairs form a nonempty affine open and therefore have
positive measure. The proved null exceptional image cannot contain this open.
This produces a genuine nonexceptional parameter, including when all generic
intersection fibers are empty.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert MeasureTheory AlgebraicIncidence
open scoped Classical

/-- Every balanced Schubert triple has a genuine nonexceptional pair of complex matrices. -/
theorem exists_not_mem_exceptionalParameters {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    ∃ gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
      gh ∉ exceptionalParameters u v w hbalanced := by
  let S := (fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
    Matrix.GeneralLinearGroup (Fin n) ℂ => matrixPairEntries (gh.1.val, gh.2.val)) ''
      exceptionalParameters u v w hbalanced
  have hzero : volume S = 0 := volume_exceptionalParameterEntries u v w hbalanced
  have hnot : ¬ invertiblePairEntryDomain n ⊆ S := by
    intro hsub
    have hpos := (isOpen_invertiblePairEntryDomain n).measure_pos volume
      (nonempty_invertiblePairEntryDomain n)
    exact hpos.ne' (measure_mono_null hsub hzero)
  obtain ⟨x, hx, hxnot⟩ := Set.not_subset.mp hnot
  let gh := (generalLinearPairCoordinatesHomeomorph n).symm ⟨x, hx⟩
  have hentries : matrixPairEntries (gh.1.val, gh.2.val) = x :=
    congrArg Subtype.val ((generalLinearPairCoordinatesHomeomorph n).apply_symm_apply ⟨x, hx⟩)
  refine ⟨gh, fun hgh => hxnot ?_⟩
  exact ⟨gh, hgh, hentries⟩

/-- The closed algebraic exceptional locus is proper. -/
theorem exceptionalParameterLocus_ne_univ {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    exceptionalParameterLocus u v w hbalanced ≠ Set.univ := by
  obtain ⟨gh, hgh⟩ := exists_not_mem_exceptionalParameters u v w hbalanced
  intro hfull
  apply hgh
  change pairPoint gh.1 gh.2 (IsLocalRing.closedPoint ℂ) ∈
    exceptionalParameterLocus u v w hbalanced
  rw [hfull]
  exact Set.mem_univ _

end SchubertIntersections
