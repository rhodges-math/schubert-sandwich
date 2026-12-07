import SchubertSandwich.SchubertIntersections.BoundaryImages
import SchubertSandwich.SchubertIntersections.IncidenceJacobian
import SchubertSandwich.AnalyticNullSets.LowerDimensionalImages

/-!
# Null parameter images of Schubert boundaries

Every boundary incidence has at least one strictly smaller cell and two cells
of no larger dimension. Its matrix-entry parameters therefore lie in a finite
union of polynomial images with smaller source dimension. The proved general
lower-dimensional image theorem makes this entire boundary image null.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert MeasureTheory
open scoped Classical

/-- Parameter images of all cell triples whose dimension sum is below the balanced sum. -/
def shortIncidenceParameterImages (n : ℕ) : Set (MatrixPairIndex n → ℂ) :=
  ⋃ a : Equiv.Perm (Fin n), ⋃ b : Equiv.Perm (Fin n), ⋃ c : Equiv.Perm (Fin n),
    ⋃ (_h : FinPermutation.length a + FinPermutation.length b + FinPermutation.length c <
      2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))),
      (fun x i => MvPolynomial.aeval x (incidenceParameterPolynomials a b c i)) '' Set.univ

/-- All lower-dimensional cell-incidence images together are null. -/
theorem volume_shortIncidenceParameterImages (n : ℕ) :
    volume (shortIncidenceParameterImages n) = 0 := by
  unfold shortIncidenceParameterImages
  apply measure_iUnion_null
  intro a
  apply measure_iUnion_null
  intro b
  apply measure_iUnion_null
  intro c
  apply measure_iUnion_null
  intro hlt
  apply AnalyticNullSets.volume_polynomial_image_of_card_lt
  rw [card_matrixPairIndex]
  exact card_cellIncidenceIndex_lt_of_length_sum a b c hlt

private theorem exists_cell_length_le {n : ℕ} (w : Equiv.Perm (Fin n))
    {P : CoordinateFlag ℂ n} (hP : P ∈ schubertSet w) :
    ∃ (a : Equiv.Perm (Fin n)) (x : CellIndex a → ℂ),
      cellFlag a x = P ∧ FinPermutation.length a ≤ FinPermutation.length w := by
  obtain ⟨a, x, haw, hx⟩ := exists_cellFlag_eq_of_mem_schubertSet w hP
  exact ⟨a, x, hx, FinPermutation.length_le_of_strongBruhatLE haw⟩

private theorem exists_cell_length_lt {n : ℕ} (w : Equiv.Perm (Fin n))
    {P : CoordinateFlag ℂ n} (hP : P ∈ schubertBoundarySet w) :
    ∃ (a : Equiv.Perm (Fin n)) (x : CellIndex a → ℂ),
      cellFlag a x = P ∧ FinPermutation.length a < FinPermutation.length w := by
  obtain ⟨a, x, _haw, _hne, hx, hlt⟩ := exists_smaller_cellFlag_of_mem_boundary w hP
  exact ⟨a, x, hx, by simpa only [card_cellIndex] using hlt⟩

private theorem entries_mem_incidencePolynomialImage {n : ℕ}
    (a b c : Equiv.Perm (Fin n)) {P : CoordinateFlag ℂ n}
    {gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hP : (P, gh) ∈ openCellIncidence a b c) :
    matrixPairEntries (gh.1.val, gh.2.val) ∈
      (fun x i => MvPolynomial.aeval x (incidenceParameterPolynomials a b c i)) '' Set.univ := by
  obtain ⟨q, hq⟩ := cellIncidencePoint_surjective a b c ⟨(P, gh), hP⟩
  have hparameters : cellIncidenceParameters q = gh :=
    congrArg (fun q : openCellIncidence a b c => q.val.2) hq
  refine ⟨cellIncidenceAffineCoordinates q, Set.mem_univ _, ?_⟩
  change (fun i => MvPolynomial.aeval (cellIncidenceAffineCoordinates q)
    (incidenceParameterPolynomials a b c i)) = matrixPairEntries (gh.1.val, gh.2.val)
  rw [aeval_incidenceParameterPolynomials,
    affineCellIncidenceParameters_left_inv, hparameters]

private theorem shortIncidenceParameterImages.mem_of_cells {n : ℕ}
    {a b c : Equiv.Perm (Fin n)} {x : CellIndex a → ℂ}
    {y : CellIndex b → ℂ} {z : CellIndex c → ℂ} {P : CoordinateFlag ℂ n}
    {gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hx : cellFlag a x = P) (hy : cellFlag b y = inverseTranslateSecond n (P, gh))
    (hz : cellFlag c z = inverseTranslateThird n (P, gh))
    (hlt : FinPermutation.length a + FinPermutation.length b + FinPermutation.length c <
      2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    matrixPairEntries (gh.1.val, gh.2.val) ∈ shortIncidenceParameterImages n := by
  apply Set.mem_iUnion.mpr
  refine ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨c, ?_⟩⟩⟩
  apply Set.mem_iUnion.mpr
  refine ⟨hlt, entries_mem_incidencePolynomialImage a b c (P := P) ?_⟩
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩

/-- Every parameter pair meeting a Schubert boundary lies in a smaller-dimensional image. -/
theorem boundaryParameterEntries.subset_short {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    (fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ =>
      matrixPairEntries (gh.1.val, gh.2.val)) '' boundaryParameters u v w ⊆
        shortIncidenceParameterImages n := by
  rintro _ ⟨gh, hgh, rfl⟩
  rcases (mem_boundaryParameters_iff u v w gh).mp hgh with h | h | h
  · rcases h with ⟨P, h₁, h₂, h₃⟩
    obtain ⟨a, x, hx, ha⟩ := exists_cell_length_lt u h₁
    obtain ⟨b, y, hy, hb⟩ := exists_cell_length_le v h₂
    obtain ⟨c, z, hz, hc⟩ := exists_cell_length_le w h₃
    exact shortIncidenceParameterImages.mem_of_cells hx hy hz (by omega)
  · rcases h with ⟨P, h₁, h₂, h₃⟩
    obtain ⟨a, x, hx, ha⟩ := exists_cell_length_le u h₁
    obtain ⟨b, y, hy, hb⟩ := exists_cell_length_lt v h₂
    obtain ⟨c, z, hz, hc⟩ := exists_cell_length_le w h₃
    exact shortIncidenceParameterImages.mem_of_cells hx hy hz (by omega)
  · rcases h with ⟨P, h₁, h₂, h₃⟩
    obtain ⟨a, x, hx, ha⟩ := exists_cell_length_le u h₁
    obtain ⟨b, y, hy, hb⟩ := exists_cell_length_le v h₂
    obtain ⟨c, z, hz, hc⟩ := exists_cell_length_lt w h₃
    exact shortIncidenceParameterImages.mem_of_cells hx hy hz (by omega)

/-- The Schubert-boundary parameter images are null in matrix-entry coordinates. -/
theorem volume_boundaryParameterEntries {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    volume ((fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
      Matrix.GeneralLinearGroup (Fin n) ℂ => matrixPairEntries (gh.1.val, gh.2.val)) ''
        boundaryParameters u v w) = 0 :=
  measure_mono_null (boundaryParameterEntries.subset_short u v w hbalanced)
    (volume_shortIncidenceParameterImages n)

end SchubertIntersections
