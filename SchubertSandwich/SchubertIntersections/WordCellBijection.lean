import SchubertSandwich.SchubertIntersections.WordCells

/-!
# The affine reduced-word parametrization is bijective

The signed root weights are units. Increasing-height recovery therefore
solves for all word parameters, and coordinate uniqueness proves that
no extra word multiplicity occurs on the open Schubert cell.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert Schubert.FinPermutation
open scoped Classical

variable {K : Type*} [Field K] {n m : ℕ}

/-- The reduced affine word has unique normalized cell coordinates. -/
theorem wordCellCoordinates_injective (a : Fin m → AdjacentPosition n)
    (hred : (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))).length = m) :
    Function.Injective (wordCellCoordinates (K := K) a) := by
  let w := applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))
  let roots := wordRootsFrom (Equiv.refl (Fin n)) (List.ofFn a)
  obtain ⟨hnodup, hset⟩ := wordRootsFrom_reduced_spec (List.ofFn a)
    (by simpa only [List.length_ofFn] using hred)
  have hpositive : ∀ p ∈ roots, p.1 < p.2 := by
    intro p hp
    have hmem : p ∈ inversionSet w.symm := hset ▸ List.mem_toFinset.mpr hp
    exact ((mem_inversionSet_iff w.symm _ _).mp hmem).1
  intro s t hcoordinates
  have hproduct : rootProduct roots (wordRootCoordinates a s) =
      rootProduct roots (wordRootCoordinates a t) := by
    rw [rootProduct_eq_cellUpper w roots hset, rootProduct_eq_cellUpper w roots hset]
    exact congrArg (cellUpper w) hcoordinates
  funext i
  have hroot : wordRootPositions a (Equiv.refl _) i ∈ roots := by
    change wordRootPositions a (Equiv.refl _) i ∈
      wordRootsFrom (Equiv.refl _) (List.ofFn a)
    rw [← ofFn_wordRootPositions a (Equiv.refl _)]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have h := rootProduct_coordinates_eq roots (wordRootCoordinates a s)
    (wordRootCoordinates a t) hpositive hnodup hproduct _ hroot
  rw [wordRootCoordinates_apply a hred, wordRootCoordinates_apply a hred] at h
  exact mul_left_cancel₀ (signedWordScales a (Equiv.refl _)
    (fun _ => (1 : Kˣ)) i).ne_zero h

/-- Every open-cell coordinate family is attained by a reduced affine word. -/
theorem wordCellCoordinates_surjective (a : Fin m → AdjacentPosition n)
    (hred : (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))).length = m) :
    Function.Surjective (wordCellCoordinates (K := K) a) := by
  let w := applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))
  let roots := wordRootsFrom (Equiv.refl (Fin n)) (List.ofFn a)
  obtain ⟨hnodup, hset⟩ := wordRootsFrom_reduced_spec (List.ofFn a)
    (by simpa only [List.length_ofFn] using hred)
  intro x
  let recovered := rootRecovery roots (cellUpper w x) n
  let q : Fin m → K := fun i => recovered (wordRootPositions a (Equiv.refl _) i)
  obtain ⟨t, ht⟩ := (signedWordScales_bijective a (Equiv.refl _)
    (fun _ => (1 : Kˣ))).surjective q
  have hcoordinates : ∀ p ∈ roots, wordRootCoordinates a t p = recovered p := by
    intro p hp
    have hroot : p ∈ List.ofFn (wordRootPositions a (Equiv.refl _)) := by
      rw [ofFn_wordRootPositions]
      exact hp
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hroot
    rw [← hi, wordRootCoordinates_apply a hred]
    exact congrFun ht i
  have hproduct : rootProduct roots (wordRootCoordinates a t) = cellUpper w x :=
    (rootProduct_congr roots _ _ hcoordinates).trans
      (rootProduct_rootRecovery_eq_cellUpper w roots hnodup hset x)
  refine ⟨t, ?_⟩
  funext p
  change rootProduct roots (wordRootCoordinates a t) (w p.val.2) (w p.val.1) = x p
  rw [hproduct]
  simpa only [cellUpper, Matrix.submatrix_apply, Equiv.symm_apply_apply] using
    cellLower_coordinate w x p

/-- Distinct reduced affine-word parameters represent distinct flags. -/
theorem simpleBruhatWordFlag_injective (a : Fin m → AdjacentPosition n)
    (hred : (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))).length = m) :
    Function.Injective (simpleBruhatWordFlag (K := K) a) := by
  intro s t heq
  apply wordCellCoordinates_injective a hred
  apply cellFlag_injective (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n)))
  rwa [simpleBruhatWordFlag_eq_cellFlag a hred, simpleBruhatWordFlag_eq_cellFlag a hred] at heq

/-- Every open Schubert-cell flag is represented by exactly one reduced affine-word parameter. -/
theorem simpleBruhatWordFlag.exists_unique_cell (a : Fin m → AdjacentPosition n)
    (hred : (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))).length = m)
    (x : CellIndex (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))) → K) :
    ∃! t : Fin m → K, simpleBruhatWordFlag a t =
      cellFlag (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))) x := by
  obtain ⟨t, ht⟩ := wordCellCoordinates_surjective a hred x
  refine ⟨t, ?_, fun s hs => simpleBruhatWordFlag_injective a hred ?_⟩
  · change simpleBruhatWordFlag a t =
      cellFlag (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))) x
    rw [simpleBruhatWordFlag_eq_cellFlag a hred, ht]
  · rw [hs, simpleBruhatWordFlag_eq_cellFlag a hred, ht]

end SchubertIntersections
