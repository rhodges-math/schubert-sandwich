import SchubertSandwich.SchubertIntersections.PluckerBoundaryLocal
import SchubertSandwich.SchubertIntersections.NonzeroLocus

/-! # Connectedness of the pivot-chart overlap in a Bruhat cell

The product of the pivot-block determinants is a polynomial in the existing cell
coordinates. Its nonzero locus is exactly the intersection with the selected pivot
chart. A crossing root curve supplies a point of that locus for a Bruhat cover.
-/

namespace SchubertIntersections

open FlagVarieties Matrix
open Schubert.FinPermutation (MonkStep)

/-- The pivot-chart defining polynomial pulled back to an affine Schubert cell. -/
noncomputable def pluckerPivotPolynomial {n : ℕ} (y w : Equiv.Perm (Fin n)) :
    MvPolynomial (CellIndex w) ℂ :=
  ∏ j : Fin (n + 1),
    (bigCellBlock y j.val (cellMatrix w (fun i => MvPolynomial.X i))).det

/-- Evaluating the cell's pivot polynomial gives the product of its pivot determinants. -/
theorem eval_pluckerPivotPolynomial {n : ℕ} (y w : Equiv.Perm (Fin n))
    (a : CellIndex w → ℂ) :
    MvPolynomial.eval a (pluckerPivotPolynomial y w) =
      ∏ j : Fin (n + 1), (bigCellBlock y j.val (cellMatrix w a)).det := by
  rw [pluckerPivotPolynomial, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [← det_map_ringHom, bigCellBlock_map, map_cellMatrix]
  simp only [MvPolynomial.eval_X]

/-- The pivot polynomial is nonzero precisely on the selected pivot chart. -/
theorem eval_pluckerPivotPolynomial_ne_zero_iff {n : ℕ} (y w : Equiv.Perm (Fin n))
    (a : CellIndex w → ℂ) :
    MvPolynomial.eval a (pluckerPivotPolynomial y w) ≠ 0 ↔ InBigCell y (cellFlag w a) := by
  rw [eval_pluckerPivotPolynomial, Finset.prod_ne_zero_iff]
  change (∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
    (bigCellBlock y j.val (cellMatrix w a)).det ≠ 0) ↔ _
  rw [show cellFlag w a = matrixFlag (cellMatrix w a) (cellMatrix_isUnit_det w a) from rfl,
    inBigCell_matrixFlag_iff]
  simp only [Finset.mem_univ, forall_true_left, isUnit_iff_ne_zero]

/-- Every nonempty pivot-chart overlap inside an affine cell is path connected. -/
theorem isPathConnected_pluckerCellOverlap {n : ℕ} (y w : Equiv.Perm (Fin n))
    (hne : ∃ a : CellIndex w → ℂ, InBigCell y (cellFlag w a)) :
    IsPathConnected {a : CellIndex w → ℂ | InBigCell y (cellFlag w a)} := by
  have hp : pluckerPivotPolynomial y w ≠ 0 := by
    obtain ⟨a, ha⟩ := hne
    intro hzero
    have hn := (eval_pluckerPivotPolynomial_ne_zero_iff y w a).mpr ha
    exact hn (by rw [hzero, map_zero])
  convert isPathConnected_nonzeroLocus hp using 1
  ext a
  exact (eval_pluckerPivotPolynomial_ne_zero_iff y w a).symm

/-- A crossing Bruhat cover has a nonempty path-connected overlap with the boundary pivot chart. -/
theorem isPathConnected_pluckerCoverOverlap {n : ℕ} (cut : Fin (n - 1))
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (h : MonkStep cut y (p, q)) :
    IsPathConnected {a : CellIndex (y * Equiv.swap p q) → ℂ |
      InBigCell y (cellFlag (y * Equiv.swap p q) a)} := by
  apply isPathConnected_pluckerCellOverlap
  let z : (CellIndex y → ℂ) × ℂ := (0, 1)
  refine ⟨pluckerBoundaryCellCoordinates y p q z, ?_⟩
  rw [cellFlag_pluckerBoundaryCellCoordinates y p q h.1 h.values_lt z (by simp [z])]
  exact pluckerBoundaryFlag_inBigCell y p q h.1 z.1 z.2

end SchubertIntersections
