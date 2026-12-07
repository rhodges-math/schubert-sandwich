import SchubertSandwich.SchubertIntersections.PluckerBoundaryChart

/-! # Closedness of the transverse family in the starting pivot chart

The adapted frame in that chart recovers the polynomial lower frame of the
transverse family. Its coordinate reader therefore gives a continuous left inverse,
so the family is closed in the entire pivot chart.
-/

namespace SchubertIntersections

open FlagVarieties Matrix Topology
open scoped Matrix.Norms.Frobenius

noncomputable section

/-- The transverse flag regarded as a point of its starting pivot chart. -/
def pluckerBoundaryBigCellPoint {n : ℕ} (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p < q) (z : (CellIndex y → ℂ) × ℂ) :
    {P : CoordinateFlag ℂ n // InBigCell y P} :=
  ⟨pluckerBoundaryFlag y p q hpq z.1 z.2,
    pluckerBoundaryFlag_inBigCell y p q hpq z.1 z.2⟩

/-- Read the transverse parameters from an arbitrary point of the starting pivot chart. -/
def pluckerBoundaryBigCellReader {n : ℕ} (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (P : {P : CoordinateFlag ℂ n // InBigCell y P}) : (CellIndex y → ℂ) × ℂ :=
  pluckerBoundaryCoordinates y p q (fun r c => bigCellMatrix P.prop (y r) c)

/-- The transverse family is continuous in the starting pivot chart. -/
theorem continuous_pluckerBoundaryBigCellPoint {n : ℕ} (y : Equiv.Perm (Fin n))
    (p q : Fin n) (hpq : p < q) : Continuous (pluckerBoundaryBigCellPoint y p q hpq) :=
  (continuous_pluckerBoundaryFlag y p q hpq).subtype_mk _

/-- Reading the transverse parameters is continuous on the full starting pivot chart. -/
theorem continuous_pluckerBoundaryBigCellReader {n : ℕ} (y : Equiv.Perm (Fin n))
    (p q : Fin n) : Continuous (pluckerBoundaryBigCellReader y p q) := by
  have hframe : Continuous (fun P : {P : CoordinateFlag ℂ n // InBigCell y P} =>
      (fun r c => bigCellMatrix P.prop (y r) c : Matrix (Fin n) (Fin n) ℂ)) := by
    apply continuous_matrix
    intro r c
    exact (continuous_bigCellMatrix y).matrix_elem (y r) c
  exact (contDiff_pluckerBoundaryCoordinates y p q 0).continuous.comp hframe

/-- Reading the starting pivot frame recovers the transverse parameters exactly. -/
theorem pluckerBoundaryBigCellReader_leftInverse {n : ℕ} (y : Equiv.Perm (Fin n))
    (p q : Fin n) (hpq : p < q) (hy : y p < y q) :
    Function.LeftInverse (pluckerBoundaryBigCellReader y p q)
      (pluckerBoundaryBigCellPoint y p q hpq) := by
  intro z
  have hframe : (fun r c => pluckerBoundaryFrame y p q z.1 z.2 (y r) c) =
      pluckerBoundaryLower y p q z.1 z.2 := by
    ext r c
    simp only [pluckerBoundaryFrame_eq_perm, permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq]
  change pluckerBoundaryCoordinates y p q
    (fun r c => bigCellMatrix (pluckerBoundaryFlag_inBigCell y p q hpq z.1 z.2) (y r) c) = z
  rw [pluckerBoundaryFlag_bigCellMatrix, hframe]
  exact pluckerBoundaryCoordinates_leftInverse y p q hy z

/-- The transverse affine family is closed in the starting permutation's pivot chart. -/
theorem pluckerBoundaryBigCellPoint.closedEmbedding {n : ℕ}
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (hpq : p < q) (hy : y p < y q) :
    IsClosedEmbedding (pluckerBoundaryBigCellPoint y p q hpq) :=
  (pluckerBoundaryBigCellReader_leftInverse y p q hpq hy).isClosedEmbedding
    (continuous_pluckerBoundaryBigCellReader y p q)
    (continuous_pluckerBoundaryBigCellPoint y p q hpq)

end

end SchubertIntersections
