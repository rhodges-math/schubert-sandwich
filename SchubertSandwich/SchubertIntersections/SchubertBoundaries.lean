import SchubertSandwich.SchubertIntersections.SchubertRankContainment

/-!
# Closed Schubert boundary loci and smaller cells

The carried Schubert boundary ideal is the finite intersection of the ideals
of strictly smaller Schubert orbit closures. Its complex point set is covered
by strictly smaller affine cells. Removing it from the Schubert variety
leaves precisely the affine cell of the indexing permutation.

## Main results

* `mem_schubertBoundarySet_iff` identifies the finite union on complex points.
* `exists_smaller_cellFlag_of_mem_boundary` gives its strict dimension bound.
* `schubertSet_sdiff_boundary_eq_range` identifies the open cell exactly.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert

/-- Membership in the boundary union is membership in a smaller Schubert variety. -/
theorem mem_schubertBoundarySet_iff {n : ℕ} (w : Equiv.Perm (Fin n))
    (P : CoordinateFlag ℂ n) :
    P ∈ schubertBoundarySet w ↔ ∃ v : Equiv.Perm (Fin n),
      FinPermutation.StrongBruhatLE v w ∧ v ≠ w ∧ P ∈ schubertSet v := by
  classical
  change P ∈ flagIdealSet (⨅ v ∈ Finset.univ.filter
    (fun v : Equiv.Perm (Fin n) => FinPermutation.StrongBruhatLE v w ∧ v ≠ w),
      schubertVariety ℂ n v) ↔ _
  rw [flagIdealSet_biInf_finset]
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, hP⟩
    exact ⟨v, hv.1, hv.2, hP⟩
  · rintro ⟨v, hv, hne, hP⟩
    exact ⟨v, ⟨hv, hne⟩, hP⟩

/-- The affine cell of a permutation does not meet its closed boundary union. -/
theorem cellFlag_not_mem_schubertBoundarySet {n : ℕ} (w : Equiv.Perm (Fin n))
    (x : CellIndex w → ℂ) : cellFlag w x ∉ schubertBoundarySet w := by
  intro h
  obtain ⟨v, hvw, hne, hX⟩ := (mem_schubertBoundarySet_iff w _).mp h
  have hwv := cellFlag_bruhatLE_of_mem_schubertSet w v x hX
  exact hne (FinPermutation.strongBruhat_antisymm hvw hwv)

/-- Every flag on the closed boundary union has coordinates in a strictly smaller affine cell. -/
theorem exists_smaller_cellFlag_of_mem_boundary {n : ℕ} (w : Equiv.Perm (Fin n))
    {P : CoordinateFlag ℂ n} (hP : P ∈ schubertBoundarySet w) :
    ∃ (v : Equiv.Perm (Fin n)) (x : CellIndex v → ℂ),
      FinPermutation.StrongBruhatLE v w ∧ v ≠ w ∧ cellFlag v x = P ∧
        Fintype.card (CellIndex v) < Fintype.card (CellIndex w) := by
  obtain ⟨u, huw, hune, hXu⟩ := (mem_schubertBoundarySet_iff w P).mp hP
  obtain ⟨v, x, hvu, hx⟩ := exists_cellFlag_eq_of_mem_schubertSet u hXu
  have hvw := FinPermutation.strongBruhat_trans hvu huw
  have hvne : v ≠ w := by
    intro heq
    subst v
    exact hune (FinPermutation.strongBruhat_antisymm huw hvu)
  refine ⟨v, x, hvw, hvne, hx, ?_⟩
  exact cell_dimension_lt_of_mem_rankBoundSet x
    ((cellFlag_mem_rankBoundSet_iff v w x).mpr hvw) hvne

/-- The Schubert variety minus the closed boundary union is exactly its affine cell. -/
theorem schubertSet_sdiff_boundary_eq_range {n : ℕ} (w : Equiv.Perm (Fin n)) :
    schubertSet w \ schubertBoundarySet w = Set.range (cellFlag (R := ℂ) w) := by
  ext P
  constructor
  · rintro ⟨hX, hnot⟩
    obtain ⟨v, x, hvw, hx⟩ := exists_cellFlag_eq_of_mem_schubertSet w hX
    by_cases heq : v = w
    · subst v
      exact ⟨x, hx⟩
    · exfalso
      apply hnot
      apply (mem_schubertBoundarySet_iff w P).mpr
      refine ⟨v, hvw, heq, ?_⟩
      rw [← hx]
      exact cellFlag_mem_schubertSet v x
  · rintro ⟨x, rfl⟩
    exact ⟨cellFlag_mem_schubertSet w x, cellFlag_not_mem_schubertBoundarySet w x⟩

end SchubertIntersections
