import SchubertSandwich.SchubertIntersections.CellIncidenceCoordinates
import SchubertSandwich.SchubertIntersections.IncidenceImages

/-!
# Closed parameter images of Schubert boundaries

Properness makes the three boundary-incidence images Zariski closed. Their
complex points are exactly the parameters where some intersection flag meets
a boundary. Away from them every Schubert-incidence point has the
unique open cell/Borel coordinates already constructed.
-/

noncomputable section

namespace SchubertIntersections

open AlgebraicGeometry FlagVarieties AlgebraicIncidence

/-- The three proper boundary-incidence images in the algebraic parameter scheme. -/
def boundaryParameterLocus {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Set (pairScheme ℂ n) :=
  Set.range (projection (schubertBoundary ℂ n u)
      (schubertVariety ℂ n v) (schubertVariety ℂ n w)) ∪
    Set.range (projection (schubertVariety ℂ n u)
      (schubertBoundary ℂ n v) (schubertVariety ℂ n w)) ∪
    Set.range (projection (schubertVariety ℂ n u)
      (schubertVariety ℂ n v) (schubertBoundary ℂ n w))

/-- Boundary parameter images are Zariski closed, with no dominance assumption. -/
theorem isClosed_boundaryParameterLocus {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    IsClosed (boundaryParameterLocus u v w) :=
  ((isClosed_range_projection _ _ _).union (isClosed_range_projection _ _ _)).union
    (isClosed_range_projection _ _ _)

/-- Complex pairs of matrices whose algebraic parameter point lies on a boundary image. -/
def boundaryParameters {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Set (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :=
  {gh | pairPoint gh.1 gh.2 (IsLocalRing.closedPoint ℂ) ∈ boundaryParameterLocus u v w}

/-- Boundary-image membership is precisely existence of an incident boundary flag. -/
theorem mem_boundaryParameters_iff {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    gh ∈ boundaryParameters u v w ↔
      (∃ P, (P, gh) ∈ threeFlagIncidence
        (schubertBoundarySet u) (schubertSet v) (schubertSet w)) ∨
      (∃ P, (P, gh) ∈ threeFlagIncidence
        (schubertSet u) (schubertBoundarySet v) (schubertSet w)) ∨
      (∃ P, (P, gh) ∈ threeFlagIncidence
        (schubertSet u) (schubertSet v) (schubertBoundarySet w)) := by
  change ((_ ∈ Set.range (projection _ _ _) ∨ _ ∈ Set.range (projection _ _ _)) ∨
    _ ∈ Set.range (projection _ _ _)) ↔ _
  rw [pairPoint_mem_range_projection_iff, pairPoint_mem_range_projection_iff,
    pairPoint_mem_range_projection_iff, or_assoc]
  rfl

/-- The same boundary images are closed in the analytic matrix topology. -/
theorem isClosed_boundaryParameters {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    IsClosed (boundaryParameters u v w) := by
  have heq : boundaryParameters u v w =
      Set.range (fun x : threeFlagIncidence
        (schubertBoundarySet u) (schubertSet v) (schubertSet w) => x.val.2) ∪
      (Set.range (fun x : threeFlagIncidence
        (schubertSet u) (schubertBoundarySet v) (schubertSet w) => x.val.2) ∪
      Set.range (fun x : threeFlagIncidence
        (schubertSet u) (schubertSet v) (schubertBoundarySet w) => x.val.2)) := by
    ext gh
    rw [mem_boundaryParameters_iff]
    simp only [Set.mem_union, Set.mem_range]
    have haux (S₁ S₂ S₃ : Set (CoordinateFlag ℂ n)) :
        (∃ P, (P, gh) ∈ threeFlagIncidence S₁ S₂ S₃) ↔
          ∃ x : threeFlagIncidence S₁ S₂ S₃, x.val.2 = gh := by
      constructor
      · rintro ⟨P, hP⟩
        exact ⟨⟨(P, gh), hP⟩, rfl⟩
      · rintro ⟨⟨⟨P, gh'⟩, hP⟩, he⟩
        change gh' = gh at he
        subst gh'
        exact ⟨P, hP⟩
    rw [haux, haux, haux]
  rw [heq]
  exact (isProperMap_threeFlagIncidenceProjection
    (isClosed_schubertBoundarySet u) (isClosed_schubertSet v)
    (isClosed_schubertSet w)).isClosedMap.isClosed_range |>.union
      (((isProperMap_threeFlagIncidenceProjection
        (isClosed_schubertSet u) (isClosed_schubertBoundarySet v)
        (isClosed_schubertSet w)).isClosedMap.isClosed_range).union
      (isProperMap_threeFlagIncidenceProjection
        (isClosed_schubertSet u) (isClosed_schubertSet v)
        (isClosed_schubertBoundarySet w)).isClosedMap.isClosed_range)

/-- Removing the boundary parameter images forces every intersection flag into all three cells. -/
theorem mem_openCellIncidence_of_not_boundary {n : ℕ}
    (u v w : Equiv.Perm (Fin n))
    {x : CoordinateFlag ℂ n ×
      (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)}
    (hX : x ∈ schubertIncidence u v w) (hfree : x.2 ∉ boundaryParameters u v w) :
    x ∈ openCellIncidence u v w := by
  rcases hX with ⟨h₁, h₂, h₃⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← schubertSet_sdiff_boundary_eq_range]
    refine ⟨h₁, fun hb => hfree ?_⟩
    exact (mem_boundaryParameters_iff u v w x.2).mpr (Or.inl ⟨x.1, hb, h₂, h₃⟩)
  · rw [← schubertSet_sdiff_boundary_eq_range]
    refine ⟨h₂, fun hb => hfree ?_⟩
    exact (mem_boundaryParameters_iff u v w x.2).mpr (Or.inr (Or.inl ⟨x.1, h₁, hb, h₃⟩))
  · rw [← schubertSet_sdiff_boundary_eq_range]
    refine ⟨h₃, fun hb => hfree ?_⟩
    exact (mem_boundaryParameters_iff u v w x.2).mpr (Or.inr (Or.inr ⟨x.1, h₁, h₂, hb⟩))

end SchubertIntersections
