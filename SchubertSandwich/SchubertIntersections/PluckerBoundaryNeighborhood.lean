import SchubertSandwich.SchubertIntersections.PluckerBoundarySurjection
import SchubertSandwich.SchubertIntersections.PluckerPivotOrder
import SchubertSandwich.SchubertIntersections.PluckerMinorCoefficient

/-! # A codimension-one Schubert neighborhood and its simple Plücker divisor

Only the two permutations of a Bruhat cover occur in the boundary pivot chart.
The transverse polynomial family therefore parametrizes the entire Schubert
neighborhood, and its crossing Plücker coordinate is the single coordinate t.
-/

namespace SchubertIntersections

open FlagVarieties Schubert Schubert.FinPermutation Topology

attribute [local irreducible] cellFlag pluckerBoundaryFlag

/-- Every point of the Schubert closure in the boundary pivot chart has unique transverse
coordinates, including the zero parameter. -/
theorem existsUnique_pluckerBoundary_of_schubert {n : ℕ} (cut : Fin (n - 1))
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (h : MonkStep cut y (p, q))
    (P : CoordinateFlag ℂ n) (hS : P ∈ schubertSet (y * Equiv.swap p q))
    (hP : InBigCell y P) :
    ∃! z : (CellIndex y → ℂ) × ℂ, pluckerBoundaryFlag y p q h.1 z.1 z.2 = P := by
  have hex : ∃ z : (CellIndex y → ℂ) × ℂ, pluckerBoundaryFlag y p q h.1 z.1 z.2 = P := by
    obtain ⟨v, x, hvw, hx⟩ := exists_cellFlag_eq_of_mem_schubertSet _ hS
    have hyv : StrongBruhatLE y v := bruhatLE_of_cellFlag_inBigCell y v x (hx.symm ▸ hP)
    have hlow := length_le_of_strongBruhatLE hyv
    have hhigh := length_le_of_strongBruhatLE hvw
    have hlength : length (y * Equiv.swap p q) = length y + 1 := h.2.2.2
    by_cases hl : length v = length y
    · have heq : y = v := eq_of_strongBruhatLE_of_length_eq hyv hl.symm
      subst v
      exact ⟨(x, 0), (pluckerBoundaryFlag_zero y p q h.1 x).trans hx⟩
    · have heq : v = y * Equiv.swap p q :=
        eq_of_strongBruhatLE_of_length_eq hvw (by omega)
      subst v
      obtain ⟨z, hz, _⟩ := existsUnique_pluckerBoundary_overlap cut y p q h x
        (hx.symm ▸ hP)
      exact ⟨z, hz.2.symm.trans hx⟩
  obtain ⟨z, hz⟩ := hex
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  exact pluckerBoundaryFlag_injective y p q h.1 h.values_lt (hz'.trans hz.symm)

/-- In the boundary pivot chart the transverse family is exactly the Schubert neighborhood. -/
theorem range_pluckerBoundaryBigCellPoint {n : ℕ} (cut : Fin (n - 1))
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (h : MonkStep cut y (p, q)) :
    Set.range (pluckerBoundaryBigCellPoint y p q h.1) =
      {P : {P : CoordinateFlag ℂ n // InBigCell y P} |
        P.val ∈ schubertSet (y * Equiv.swap p q)} := by
  ext P
  constructor
  · rintro ⟨z, rfl⟩
    exact pluckerBoundaryFlag_mem_schubertSet y p q h.1 h.values_lt z.1 z.2
  · intro hP
    obtain ⟨z, hz, _⟩ := existsUnique_pluckerBoundary_of_schubert cut y p q h P.val hP P.prop
    exact ⟨z, Subtype.ext hz⟩

/-- The boundary chart of a Schubert cover is the affine space of the boundary cell and t. -/
noncomputable def pluckerBoundaryHomeomorph {n : ℕ} (cut : Fin (n - 1))
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (h : MonkStep cut y (p, q)) :
    ((CellIndex y → ℂ) × ℂ) ≃ₜ
      {P : {P : CoordinateFlag ℂ n // InBigCell y P} |
        P.val ∈ schubertSet (y * Equiv.swap p q)} := by
  let hemb := pluckerBoundaryBigCellPoint.closedEmbedding y p q h.1 h.values_lt
  exact hemb.toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_pluckerBoundaryBigCellPoint cut y p q h))

/-- The affine neighborhood's homeomorphism has the polynomial transverse flag as its value. -/
theorem pluckerBoundaryHomeomorph_apply {n : ℕ} (cut : Fin (n - 1))
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (h : MonkStep cut y (p, q))
    (z : (CellIndex y → ℂ) × ℂ) :
    (pluckerBoundaryHomeomorph cut y p q h z).val.val =
      pluckerBoundaryFlag y p q h.1 z.1 z.2 := rfl

/-- The Plücker divisor in the transverse Schubert chart is the single coordinate hyperplane t=0. -/
theorem pluckerBoundaryFlag_mem_divisor_iff {n : ℕ} (cut : Fin (n - 1))
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (h : MonkStep cut y (p, q))
    (z : (CellIndex y → ℂ) × ℂ) :
    pluckerBoundaryFlag y p q h.1 z.1 z.2 ∈ pluckerDivisor (y * Equiv.swap p q) cut ↔
      z.2 = 0 := by
  unfold pluckerBoundaryFlag
  rw [matrixFlag_mem_pluckerDivisor_iff,
    pluckerCutCoordinate_boundary y cut p q h.2.1 h.2.2.1 h.values_lt]

end SchubertIntersections
