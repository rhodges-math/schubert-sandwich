import SchubertSandwich.SchubertIntersections.FramedIncidenceTopology
import SchubertSandwich.SchubertIntersections.PluckerBoundaryIncidence
import SchubertSandwich.SchubertIntersections.PluckerBoundaryNeighborhood

/-! # Open incidence charts along the crossing boundary -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Topology
open Schubert.FinPermutation (MonkStep)

private def boundaryFrame {n : ℕ} (y : Equiv.Perm (Fin n)) (p q : Fin n) (hpq : p < q)
    (x : (CellIndex y → ℂ) × ℂ) : Matrix.GeneralLinearGroup (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.mk'' (pluckerBoundaryFrame y p q x.1 x.2)
    (pluckerBoundaryFrame_isUnit_det y p q hpq x.1 x.2)

private theorem boundaryFrame_continuous {n : ℕ} (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p < q) : Continuous (boundaryFrame y p q hpq) :=
  continuous_matrixUnits_of_continuous _ (continuous_pluckerBoundaryFrame y p q)
    (fun x => pluckerBoundaryFrame_isUnit_det y p q hpq x.1 x.2)

private theorem boundaryFrame_flag_embedding {n : ℕ} (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (cut : Fin (n - 1)) (hs : MonkStep cut y (p, q)) :
    IsEmbedding (frameFlag ∘ boundaryFrame y p q hs.1) :=
  IsEmbedding.subtypeVal.comp
    (IsEmbedding.subtypeVal.comp (pluckerBoundaryHomeomorph cut y p q hs).isEmbedding)

private def boundaryProductHomeomorph {n : ℕ} (u y w : Equiv.Perm (Fin n)) :
    (CellIncidenceCoordinates u y w × ℂ) ≃ₜ
      FramedIncidenceProduct n (CellIndex u → ℂ) ((CellIndex y → ℂ) × ℂ) (CellIndex w → ℂ) :=
  ((cellIncidenceProductHomeomorph u y w).prodCongr (Homeomorph.refl ℂ)).trans
    { toFun := fun x => (x.1.1, (x.1.2.1, x.2), x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2)
      invFun := fun x => ((x.1, x.2.1.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2), x.2.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

private def boundaryFramedIncidence {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (p q : Fin n) (hpq : p < q) :=
  threeFlagIncidence (Set.range (cellFlag (R := ℂ) u))
    (Set.range (frameFlag ∘ boundaryFrame y p q hpq)) (Set.range (cellFlag (R := ℂ) w))

private theorem boundaryFramedIncidence_eq {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q)) :
    boundaryFramedIncidence u y w p q hs.1 =
      threeFlagIncidence (Set.range (cellFlag (R := ℂ) u))
        {P | P ∈ schubertSet (y * Equiv.swap p q) ∧ InBigCell y P}
        (Set.range (cellFlag (R := ℂ) w)) := by
  unfold boundaryFramedIncidence
  congr 1
  ext P
  constructor
  · rintro ⟨⟨a, s⟩, rfl⟩
    exact ⟨pluckerBoundaryFlag_mem_schubertSet y p q hs.1 hs.values_lt a s,
      pluckerBoundaryFlag_inBigCell y p q hs.1 a s⟩
  · intro h
    obtain ⟨z, hz, _⟩ := existsUnique_pluckerBoundary_of_schubert cut y p q hs P h.1 h.2
    exact ⟨z, hz⟩

private theorem boundaryFramedIncidence_subset {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q)) :
    boundaryFramedIncidence u y w p q hs.1 ⊆ schubertIncidence u (y * Equiv.swap p q) w := by
  rw [boundaryFramedIncidence_eq u y w cut p q hs]
  rintro x ⟨⟨a, ha⟩, h₂, ⟨c, hc⟩⟩
  exact ⟨ha ▸ cellFlag_mem_schubertSet u a, h₂.1, hc ▸ cellFlag_mem_schubertSet w c⟩

/-- The Schubert incidence neighborhood with first and third flags in their open cells
and second flag in the chosen boundary pivot chart. -/
def boundaryIncidenceRegion {n : ℕ} (u y w : Equiv.Perm (Fin n)) (p q : Fin n) :
    Set (schubertIncidence u (y * Equiv.swap p q) w) :=
  {x | x.val.1 ∉ schubertBoundarySet u ∧ InBigCell y (inverseTranslateSecond n x.val) ∧
    inverseTranslateThird n x.val ∉ schubertBoundarySet w}

private theorem boundaryIncidenceRegion_open {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (p q : Fin n) : IsOpen (boundaryIncidenceRegion u y w p q) :=
  ((isClosed_schubertBoundarySet u).isOpen_compl.preimage
    (continuous_fst.comp continuous_subtype_val)).inter
    ((isOpen_setOf_inBigCell y).preimage ((continuous_inverseTranslateSecond n).comp
      continuous_subtype_val) |>.inter ((isClosed_schubertBoundarySet w).isOpen_compl.preimage
        ((continuous_inverseTranslateThird n).comp continuous_subtype_val)))

private theorem boundaryFramedIncidence_range {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q)) :
    Set.range (Set.inclusion (boundaryFramedIncidence_subset u y w cut p q hs)) =
      boundaryIncidenceRegion u y w p q := by
  rw [Set.range_inclusion]
  ext x
  change x.val ∈ boundaryFramedIncidence u y w p q hs.1 ↔
    x.val.1 ∉ schubertBoundarySet u ∧ InBigCell y (inverseTranslateSecond n x.val) ∧
      inverseTranslateThird n x.val ∉ schubertBoundarySet w
  rw [boundaryFramedIncidence_eq u y w cut p q hs, ← schubertSet_sdiff_boundary_eq_range u,
    ← schubertSet_sdiff_boundary_eq_range w]
  change (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) ↔ _
  exact ⟨fun h => ⟨h.1.2, h.2.1.2, h.2.2.2⟩, fun h =>
    ⟨⟨x.prop.1, h.1⟩, ⟨x.prop.2.1, h.2.1⟩, ⟨x.prop.2.2, h.2.2⟩⟩⟩

/-- The Schubert incidence point of balanced cell coordinates and a transverse parameter. -/
def boundaryIncidenceSchubertPoint {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q))
    (d : CellIncidenceCoordinates u y w × ℂ) : schubertIncidence u (y * Equiv.swap p q) w :=
  Set.inclusion (boundaryFramedIncidence_subset u y w cut p q hs)
    (framedIncidencePoint (cellFrame u) (boundaryFrame y p q hs.1) (cellFrame w)
      (boundaryProductHomeomorph u y w d))

private def boundaryIncidenceHomeomorph {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q)) :
    (CellIncidenceCoordinates u y w × ℂ) ≃ₜ boundaryFramedIncidence u y w p q hs.1 :=
  (boundaryProductHomeomorph u y w).trans
    (framedIncidenceHomeomorph (cellFrame u) (boundaryFrame y p q hs.1) (cellFrame w)
      (continuous_cellFrame u) (boundaryFrame_continuous y p q hs.1) (continuous_cellFrame w)
      (isEmbedding_cellFlag u) (boundaryFrame_flag_embedding y p q cut hs) (isEmbedding_cellFlag w))

/-- Boundary coordinates range over exactly the indicated open Schubert incidence region. -/
theorem boundaryIncidenceSchubertPoint_range {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q)) :
    Set.range (boundaryIncidenceSchubertPoint u y w cut p q hs) =
      boundaryIncidenceRegion u y w p q := by
  change Set.range (Set.inclusion (boundaryFramedIncidence_subset u y w cut p q hs) ∘
    boundaryIncidenceHomeomorph u y w cut p q hs) = _
  rw [(boundaryIncidenceHomeomorph u y w cut p q hs).surjective.range_comp]
  exact boundaryFramedIncidence_range u y w cut p q hs

/-- Boundary cell coordinates form an open embedding into the full Schubert incidence. -/
theorem boundaryIncidenceSchubertPoint.isOpenEmbedding {n : ℕ}
    (u y w : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (p q : Fin n)
    (hs : MonkStep cut y (p, q)) :
    IsOpenEmbedding (boundaryIncidenceSchubertPoint u y w cut p q hs) := by
  have hi : IsOpenEmbedding (Set.inclusion (boundaryFramedIncidence_subset u y w cut p q hs)) :=
    ⟨IsEmbedding.inclusion _, boundaryFramedIncidence_range u y w cut p q hs ▸
      boundaryIncidenceRegion_open u y w p q⟩
  exact hi.comp (boundaryIncidenceHomeomorph u y w cut p q hs).isOpenEmbedding

/-- The first flag of a boundary incidence point is its normalized cell flag. -/
theorem boundaryIncidenceSchubertPoint_first {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q))
    (d : CellIncidenceCoordinates u y w × ℂ) :
    (boundaryIncidenceSchubertPoint u y w cut p q hs d).val.1 = cellFlag u d.1.first := rfl

/-- The second flag of a boundary incidence point is its transverse cell flag. -/
theorem boundaryIncidenceSchubertPoint_second {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q))
    (d : CellIncidenceCoordinates u y w × ℂ) :
    inverseTranslateSecond n (boundaryIncidenceSchubertPoint u y w cut p q hs d).val =
      pluckerBoundaryFlag y p q hs.1 d.1.second d.2 :=
  framedIncidencePoint_second (cellFrame u) (boundaryFrame y p q hs.1) (cellFrame w) _

/-- The third flag of a boundary incidence point is its ordinary cell flag. -/
theorem boundaryIncidenceSchubertPoint_third {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q))
    (d : CellIncidenceCoordinates u y w × ℂ) :
    inverseTranslateThird n (boundaryIncidenceSchubertPoint u y w cut p q hs d).val =
      cellFlag w d.1.third :=
  framedIncidencePoint_third (cellFrame u) (boundaryFrame y p q hs.1) (cellFrame w) _

/-- The translating matrices of the boundary chart are the affine incidence polynomials. -/
theorem boundaryIncidencePoint_parameters {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q))
    (d : CellIncidenceCoordinates u y w × ℂ) :
    let gh := (boundaryIncidenceSchubertPoint u y w cut p q hs d).val.2
    (gh.1.val, gh.2.val) = affineBoundaryIncidence u y w p q
      (cellIncidenceAffineCoordinates d.1) d.2 := by
  change
    ((cellFrame u d.1.first * d.1.secondBorel.val * (boundaryFrame y p q hs.1
      (d.1.second, d.2))⁻¹).val, (cellFrame u d.1.first * d.1.thirdBorel.val *
      (cellFrame w d.1.third)⁻¹).val) = _
  simp only [affineBoundaryIncidence, cellIncidenceAffineCoordinates, Sum.elim_inl, Sum.elim_inr,
    upperMatrixLinear_coordinates d.1.secondBorel.prop,
    upperMatrixLinear_coordinates d.1.thirdBorel.prop, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_inv, coe_cellFrame, boundaryFrame]
  rfl

end SchubertIntersections
