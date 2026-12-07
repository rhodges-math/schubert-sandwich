import SchubertSandwich.SchubertIntersections.CellIncidenceTopology

/-!
# Open affine charts inside the Schubert incidence

The affine three-cell incidence is the complement of the three analytic
boundary conditions in the closed Schubert incidence. Its coordinate map is
therefore an open embedding into the proper incidence space.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

/-- Ambient flags meeting any of the three Schubert boundary conditions. -/
def boundaryFlagRegion {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Set (CoordinateFlag ℂ n ×
      (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)) :=
  {q | q.1 ∈ schubertBoundarySet u} ∪
    ({q | inverseTranslateSecond n q ∈ schubertBoundarySet v} ∪
      {q | inverseTranslateThird n q ∈ schubertBoundarySet w})

/-- The three ambient boundary conditions form an analytically closed set. -/
theorem isClosed_boundaryFlagRegion {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    IsClosed (boundaryFlagRegion u v w) :=
  ((isClosed_schubertBoundarySet u).preimage continuous_fst).union
    (((isClosed_schubertBoundarySet v).preimage (continuous_inverseTranslateSecond n)).union
      ((isClosed_schubertBoundarySet w).preimage (continuous_inverseTranslateThird n)))

/-- Removing the three boundary conditions from the incidence
gives the open cell incidence. -/
theorem openCellIncidence.eq_sdiff_boundary {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) :
    openCellIncidence u v w = schubertIncidence u v w \ boundaryFlagRegion u v w := by
  change threeFlagIncidence _ _ _ = _
  rw [← schubertSet_sdiff_boundary_eq_range u, ← schubertSet_sdiff_boundary_eq_range v,
    ← schubertSet_sdiff_boundary_eq_range w]
  ext q
  change ((q.1 ∈ schubertSet u ∧ q.1 ∉ schubertBoundarySet u) ∧
    (inverseTranslateSecond n q ∈ schubertSet v ∧
      inverseTranslateSecond n q ∉ schubertBoundarySet v) ∧
    (inverseTranslateThird n q ∈ schubertSet w ∧
      inverseTranslateThird n q ∉ schubertBoundarySet w)) ↔
    (q.1 ∈ schubertSet u ∧ inverseTranslateSecond n q ∈ schubertSet v ∧
      inverseTranslateThird n q ∈ schubertSet w) ∧
    ¬ (q.1 ∈ schubertBoundarySet u ∨
      inverseTranslateSecond n q ∈ schubertBoundarySet v ∨
      inverseTranslateThird n q ∈ schubertBoundarySet w)
  constructor
  · rintro ⟨⟨h₁, hn₁⟩, ⟨h₂, hn₂⟩, ⟨h₃, hn₃⟩⟩
    refine ⟨⟨h₁, h₂, h₃⟩, ?_⟩
    rintro (h | h | h)
    · exact hn₁ h
    · exact hn₂ h
    · exact hn₃ h
  · rintro ⟨⟨h₁, h₂, h₃⟩, hn⟩
    exact ⟨⟨h₁, fun h => hn (Or.inl h)⟩,
      ⟨h₂, fun h => hn (Or.inr (Or.inl h))⟩, ⟨h₃, fun h => hn (Or.inr (Or.inr h))⟩⟩

/-- The open-cell incidence inclusion is an open embedding into the incidence. -/
theorem openCellIncidenceInclusion.isOpenEmbedding {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Topology.IsOpenEmbedding
      (Set.inclusion (openCellIncidence_subset_incidence u v w)) := by
  refine ⟨Topology.IsEmbedding.inclusion _, ?_⟩
  have hrange : Set.range (Set.inclusion (openCellIncidence_subset_incidence u v w)) =
      {q : schubertIncidence u v w | q.val ∉ boundaryFlagRegion u v w} := by
    rw [Set.range_inclusion]
    ext q
    change q.val ∈ openCellIncidence u v w ↔ q.val ∉ boundaryFlagRegion u v w
    rw [openCellIncidence.eq_sdiff_boundary]
    exact ⟨And.right, fun h => ⟨q.prop, h⟩⟩
  rw [hrange]
  exact ((isClosed_boundaryFlagRegion u v w).preimage continuous_subtype_val).isOpen_compl

/-- The affine cell/Borel coordinates as points of the Schubert incidence. -/
def cellIncidenceSchubertPoint {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) : schubertIncidence u v w :=
  ⟨(cellIncidencePoint c).val,
    openCellIncidence_subset_incidence u v w (cellIncidencePoint c).prop⟩

/-- Affine cell/Borel coordinates form an open embedding into the proper incidence. -/
theorem cellIncidenceSchubertPoint.isOpenEmbedding {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Topology.IsOpenEmbedding (cellIncidenceSchubertPoint (u := u) (v := v) (w := w)) :=
  (openCellIncidenceInclusion.isOpenEmbedding u v w).comp
    (cellIncidenceCoordinatesHomeomorph u v w).isOpenEmbedding

/-- The incidence projection reads the two translating coordinate matrices. -/
@[simp] theorem cellIncidenceSchubertPoint.projection {n : ℕ}
    {u v w : Equiv.Perm (Fin n)} (c : CellIncidenceCoordinates u v w) :
    schubertIncidenceProjection u v w (cellIncidenceSchubertPoint c) = cellIncidenceParameters c :=
  rfl

end SchubertIntersections
