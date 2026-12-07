import SchubertSandwich.SchubertIntersections.SignedWord
import SchubertSandwich.SchubertIntersections.RootSupport
import Mathlib.Data.List.FinRange

/-!
# Reduced affine words in normalized Schubert cells

Signed prefix weights place the affine word parameters at their distinct
positive roots. The normalized-root product identity then identifies the
word matrix with its cell frame times an invertible diagonal factor.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert Schubert.FinPermutation
open scoped Classical

variable {K : Type*} [Field K] {n m : ℕ}

/-- Extend the signed affine word parameters from their root positions by zero elsewhere. -/
def wordRootCoordinates (a : Fin m → AdjacentPosition n) (t : Fin m → K) :
    (Fin n × Fin n) → K :=
  Function.extend (wordRootPositions a (Equiv.refl _))
    (fun i => (signedWordScales a (Equiv.refl _) (fun _ => (1 : Kˣ)) i : K) * t i)
    (fun _ => 0)

/-- Reducedness makes the concrete word-root position function injective. -/
theorem wordRootPositions_injective (a : Fin m → AdjacentPosition n)
    (hred : (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))).length = m) :
    Function.Injective (wordRootPositions a (Equiv.refl _)) := by
  apply List.nodup_ofFn.mp
  rw [ofFn_wordRootPositions]
  exact (wordRootsFrom_reduced_spec (List.ofFn a)
    (by simpa only [List.length_ofFn] using hred)).1

/-- Extension reads the original signed coefficient at every word root. -/
theorem wordRootCoordinates_apply (a : Fin m → AdjacentPosition n)
    (hred : (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))).length = m)
    (t : Fin m → K) (i : Fin m) :
    wordRootCoordinates a t (wordRootPositions a (Equiv.refl _) i) =
      (signedWordScales a (Equiv.refl _) (fun _ => (1 : Kˣ)) i : K) * t i :=
  (wordRootPositions_injective a hred).extend_apply _ _ i

/-- The indexed ordered transvections are the root-product producer at the same coefficients. -/
theorem rootProduct_wordRootCoordinates (a : Fin m → AdjacentPosition n)
    (hred : (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))).length = m)
    (t : Fin m → K) :
    rootProduct (wordRootsFrom (Equiv.refl _) (List.ofFn a)) (wordRootCoordinates a t) =
      (List.ofFn (fun i => Matrix.transvection
        (wordRootPositions a (Equiv.refl _) i).1 (wordRootPositions a (Equiv.refl _) i).2
        ((signedWordScales a (Equiv.refl _) (fun _ => (1 : Kˣ)) i : K) * t i))).prod := by
  unfold rootProduct
  rw [← ofFn_wordRootPositions a (Equiv.refl _), List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  dsimp only [Function.comp_apply]
  rw [wordRootCoordinates_apply a hred]

/-- The normalized inversion coordinates read from the reduced affine word. -/
def wordCellCoordinates (a : Fin m → AdjacentPosition n) (t : Fin m → K) :
    CellIndex (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))) → K :=
  rootProductCellCoordinates (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n)))
    (wordRootsFrom (Equiv.refl _) (List.ofFn a)) (wordRootCoordinates a t)

/-- The affine word matrix is its normalized cell frame times an invertible diagonal. -/
theorem simpleBruhatWord_eq_cell_diagonal (a : Fin m → AdjacentPosition n)
    (hred : (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))).length = m)
    (t : Fin m → K) :
    (simpleBruhatWord a t).val =
      cellMatrix (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n)))
        (wordCellCoordinates a t) * Matrix.diagonal
          (fun j => ((signedWordEnd a (Equiv.refl _) (fun _ => (1 : Kˣ))).2 j : K)) := by
  have hset := (wordRootsFrom_reduced_spec (List.ofFn a)
    (by simpa only [List.length_ofFn] using hred)).2
  rw [simpleBruhatWord_root_factor, ← rootProduct_wordRootCoordinates a hred,
    simpleBruhatWord_zero_diagonal, ← Matrix.mul_assoc,
    rootProduct_mul_perm_eq_cellMatrix _ _ hset]
  rfl

/-- The coordinate flag of the affine Bruhat word. -/
def simpleBruhatWordFlag (a : Fin m → AdjacentPosition n) (t : Fin m → K) :
    CoordinateFlag K n :=
  matrixFlag (simpleBruhatWord a t).val
    ((Matrix.isUnit_iff_isUnit_det _).mp (simpleBruhatWord a t).isUnit)

/-- Every reduced affine word represents its normalized open-cell flag. -/
theorem simpleBruhatWordFlag_eq_cellFlag (a : Fin m → AdjacentPosition n)
    (hred : (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))).length = m)
    (t : Fin m → K) :
    simpleBruhatWordFlag a t =
      cellFlag (applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n)))
        (wordCellCoordinates a t) := by
  let w := applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))
  let D := Matrix.diagonal
    (fun j => ((signedWordEnd a (Equiv.refl _) (fun _ => (1 : Kˣ))).2 j : K))
  have hm : (simpleBruhatWord a t).val = cellMatrix w (wordCellCoordinates a t) * D :=
    simpleBruhatWord_eq_cell_diagonal a hred t
  have hD : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_iff.mpr (fun j _ => (signedWordEnd a (Equiv.refl _)
      (fun _ => (1 : Kˣ))).2 j |>.isUnit)
  have hprod : IsUnit (cellMatrix w (wordCellCoordinates a t) * D).det := by
    rw [← hm]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (simpleBruhatWord a t).isUnit
  calc
    simpleBruhatWordFlag a t =
        matrixFlag (cellMatrix w (wordCellCoordinates a t) * D) hprod := matrixFlag_congr' hm
    _ = cellFlag w (wordCellCoordinates a t) :=
      matrixFlag_mul_of_upper _ D (cellMatrix_isUnit_det w _) hprod hD
        (Matrix.blockTriangular_diagonal _)

end SchubertIntersections
