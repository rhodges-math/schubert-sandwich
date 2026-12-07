import SchubertSandwich.SchubertIntersections.RootReconstruction
import SchubertSandwich.FlagVarieties.TypeA.Permutations.WordRoots

/-!
# Support of products on inversion roots

The inverse inversion set is closed under increasing paths. Products of its
root transvections therefore have no other off-diagonal entries. Combined
with increasing-height recovery, this gives every normalized cell matrix.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert
open scoped Classical

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A transitive root support remains closed under arbitrary products of its transvections. -/
theorem rootProduct_apply_eq_zero_of_not_mem (S : Set (Fin n × Fin n))
    (htrans : ∀ i j k, (i, j) ∈ S → (j, k) ∈ S → (i, k) ∈ S)
    (roots : List (Fin n × Fin n)) (x : (Fin n × Fin n) → R)
    (hroots : ∀ p ∈ roots, p ∈ S) (i j : Fin n)
    (hij : i ≠ j) (hnot : (i, j) ∉ S) : rootProduct roots x i j = 0 := by
  induction roots generalizing i j with
  | nil => exact Matrix.one_apply_ne hij
  | cons p roots ih =>
    have hp := hroots p List.mem_cons_self
    have htail : ∀ q ∈ roots, q ∈ S := fun q hq => hroots q (List.mem_cons_of_mem p hq)
    change (Matrix.transvection p.1 p.2 (x p) * rootProduct roots x) i j = 0
    by_cases hi : i = p.1
    · subst i
      have hpj : p.2 ≠ j := by
        intro heq
        apply hnot
        rw [← heq]
        exact hp
      have hnot' : (p.2, j) ∉ S := fun h => hnot (htrans p.1 p.2 j hp h)
      rw [Matrix.transvection_mul_apply_same, ih htail _ _ hij hnot,
        ih htail _ _ hpj hnot', mul_zero, add_zero]
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi]
      exact ih htail _ _ hij hnot

/-- Inversion roots are closed under increasing paths. -/
theorem inversionSet_transitive (w : Equiv.Perm (Fin n)) (i j k : Fin n)
    (hij : (i, j) ∈ FinPermutation.inversionSet w)
    (hjk : (j, k) ∈ FinPermutation.inversionSet w) :
    (i, k) ∈ FinPermutation.inversionSet w := by
  have h₁ := (FinPermutation.mem_inversionSet_iff w i j).mp hij
  have h₂ := (FinPermutation.mem_inversionSet_iff w j k).mp hjk
  exact (FinPermutation.mem_inversionSet_iff w i k).mpr
    ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- The normalized upper cell factor has no off-diagonal entries outside inverse inversions. -/
theorem cellUpper_eq_zero_off_inversions (w : Equiv.Perm (Fin n))
    (x : CellIndex w → R) (i j : Fin n) (hij : i ≠ j)
    (hnot : (i, j) ∉ FinPermutation.inversionSet w.symm) : cellUpper w x i j = 0 := by
  have hne : w.symm i ≠ w.symm j := fun h => hij (w.symm.injective h)
  have hn : (w.symm j, w.symm i) ∉ FinPermutation.inversionSet w := by
    intro hp
    have h := (FinPermutation.mem_inversionSet_iff w _ _).mp hp
    apply hnot
    apply (FinPermutation.mem_inversionSet_iff w.symm i j).mpr
    exact ⟨by simpa only [Equiv.apply_symm_apply] using h.2, h.1⟩
  simp only [cellUpper, Matrix.submatrix_apply, cellLower, hne, ite_false, dite_eq_right hn]

/-- Recovery gives the whole normalized upper cell matrix, including all zero entries. -/
theorem rootProduct_rootRecovery_eq_cellUpper (w : Equiv.Perm (Fin n))
    (roots : List (Fin n × Fin n)) (hnodup : roots.Nodup)
    (hset : roots.toFinset = FinPermutation.inversionSet w.symm)
    (x : CellIndex w → R) :
    rootProduct roots
      (rootRecovery roots (cellUpper w x) n) =
        cellUpper w x := by
  have hsupport : ∀ p ∈ roots, p ∈ (FinPermutation.inversionSet w.symm :
      Set (Fin n × Fin n)) := by
    intro p hp
    rw [← hset]
    exact List.mem_toFinset.mpr hp
  have hpositive : ∀ p ∈ roots, p.1 < p.2 := by
    intro p hp
    exact ((FinPermutation.mem_inversionSet_iff w.symm p.1 p.2).mp (hsupport p hp)).1
  ext i j
  by_cases hij : i = j
  · subst j
    rw [rootProduct_diag roots _ hpositive, cellUpper_diag]
  · by_cases hmem : (i, j) ∈ FinPermutation.inversionSet w.symm
    · have hroot : (i, j) ∈ roots :=
        List.mem_toFinset.mp (hset.symm ▸ hmem)
      exact rootRecovery_matches_all roots (cellUpper w x) hpositive hnodup (i, j) hroot
    · rw [rootProduct_apply_eq_zero_of_not_mem
        (FinPermutation.inversionSet w.symm : Set (Fin n × Fin n))
        (inversionSet_transitive w.symm) roots _ hsupport i j hij hmem,
        cellUpper_eq_zero_off_inversions w x i j hij hmem]

/-- Read the normalized cell coordinates of a product at the canonical root positions. -/
def rootProductCellCoordinates (w : Equiv.Perm (Fin n))
    (roots : List (Fin n × Fin n)) (t : (Fin n × Fin n) → R) :
    CellIndex w → R :=
  fun p => rootProduct roots t (w p.val.2) (w p.val.1)

/-- Every canonical positive-root product is exactly its normalized upper cell matrix. -/
theorem rootProduct_eq_cellUpper (w : Equiv.Perm (Fin n))
    (roots : List (Fin n × Fin n))
    (hset : roots.toFinset = FinPermutation.inversionSet w.symm)
    (t : (Fin n × Fin n) → R) :
    rootProduct roots t =
      cellUpper w (rootProductCellCoordinates w roots t) := by
  have hsupport : ∀ p ∈ roots, p ∈ (FinPermutation.inversionSet w.symm :
      Set (Fin n × Fin n)) := by
    intro p hp
    rw [← hset]
    exact List.mem_toFinset.mpr hp
  have hpositive : ∀ p ∈ roots, p.1 < p.2 := by
    intro p hp
    exact ((FinPermutation.mem_inversionSet_iff w.symm p.1 p.2).mp (hsupport p hp)).1
  ext i j
  by_cases hij : i = j
  · subst j
    rw [rootProduct_diag roots _ hpositive, cellUpper_diag]
  · by_cases hmem : (i, j) ∈ FinPermutation.inversionSet w.symm
    · have hdata := (FinPermutation.mem_inversionSet_iff w.symm i j).mp hmem
      have hroot : (w.symm j, w.symm i) ∈ FinPermutation.inversionSet w := by
        apply (FinPermutation.mem_inversionSet_iff w _ _).mpr
        exact ⟨hdata.2, by simpa only [Equiv.apply_symm_apply] using hdata.1⟩
      have hne : w.symm i ≠ w.symm j := fun heq => hij (w.symm.injective heq)
      simp only [cellUpper, Matrix.submatrix_apply, cellLower, hne, ite_false,
        dite_eq_left hroot, rootProductCellCoordinates, Equiv.apply_symm_apply]
    · rw [rootProduct_apply_eq_zero_of_not_mem
        (FinPermutation.inversionSet w.symm : Set (Fin n × Fin n))
        (inversionSet_transitive w.symm) roots _ hsupport i j hij hmem,
        cellUpper_eq_zero_off_inversions w _ i j hij hmem]

/-- Multiplying a canonical root product by its permutation frame is its normalized cell frame. -/
theorem rootProduct_mul_perm_eq_cellMatrix (w : Equiv.Perm (Fin n))
    (roots : List (Fin n × Fin n))
    (hset : roots.toFinset = FinPermutation.inversionSet w.symm)
    (t : (Fin n × Fin n) → R) :
    rootProduct roots t *
        (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) =
      cellMatrix w (rootProductCellCoordinates w roots t) := by
  rw [rootProduct_eq_cellUpper w roots hset]
  exact (cellMatrix_eq_upper_perm w _).symm
end SchubertIntersections
