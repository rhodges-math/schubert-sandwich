import SchubertSandwich.SchubertIntersections.PluckerBoundaryEmbedding
import SchubertSandwich.SchubertIntersections.PluckerCellOverlap
import Mathlib.Topology.Connected.Clopen

/-! # The punctured transverse family covers the pivot-chart overlap

Its image is open by the inverse function theorem and closed relative to the
overlap by the polynomial coordinate inverse in the starting chart. The overlap
is a nonempty connected polynomial open, so that image is the entire overlap.
-/

namespace SchubertIntersections

open FlagVarieties Topology
open Schubert.FinPermutation (MonkCover MonkStep)
open scoped Topology

attribute [local irreducible] cellFlag pluckerBoundaryFlag

/-- The punctured transverse parameters have open image in the exchanged affine cell. -/
theorem isOpen_pluckerBoundaryCellImage {n : ℕ} (cut : Fin (n - 1))
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (h : MonkStep cut y (p, q)) :
    IsOpen (pluckerBoundaryCellCoordinates y p q ''
      {z : (CellIndex y → ℂ) × ℂ | z.2 ≠ 0}) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  rw [← pluckerBoundaryCellCoordinates_map_nhds cut y p q h z hz]
  change (pluckerBoundaryCellCoordinates y p q) ⁻¹'
    (pluckerBoundaryCellCoordinates y p q '' {a | a.2 ≠ 0}) ∈ 𝓝 z
  have hs : ∀ᶠ a : (CellIndex y → ℂ) × ℂ in 𝓝 z, a.2 ≠ 0 :=
    (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hz
  filter_upwards [hs] with a ha
  exact ⟨a, ha, rfl⟩

/-- The punctured image is closed relative to the overlap with the boundary pivot chart. -/
theorem isClosed_pluckerBoundaryImage_overlap {n : ℕ} (cut : Fin (n - 1))
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (h : MonkStep cut y (p, q)) :
    IsClosed ((Subtype.val :
      {a : CellIndex (y * Equiv.swap p q) → ℂ |
        InBigCell y (cellFlag (y * Equiv.swap p q) a)} → _) ⁻¹'
      (pluckerBoundaryCellCoordinates y p q '' {z | z.2 ≠ 0})) := by
  let w := y * Equiv.swap p q
  let Ω := {a : CellIndex w → ℂ | InBigCell y (cellFlag w a)}
  let f : Ω → {P : CoordinateFlag ℂ n // InBigCell y P} :=
    fun a => ⟨cellFlag w a.val, a.prop⟩
  have hf : Continuous f :=
    ((continuous_cellFlag w).comp continuous_subtype_val).subtype_mk _
  have hemb := pluckerBoundaryBigCellPoint.closedEmbedding y p q h.1 h.values_lt
  have hclosed := hemb.isClosed_range.preimage hf
  have heq : f ⁻¹' Set.range (pluckerBoundaryBigCellPoint y p q h.1) =
      (Subtype.val : Ω → _) ⁻¹'
        (pluckerBoundaryCellCoordinates y p q '' {z | z.2 ≠ 0}) := by
    ext a
    constructor
    · rintro ⟨z, hz⟩
      have hflag : pluckerBoundaryFlag y p q h.1 z.1 z.2 = cellFlag w a.val :=
        congrArg Subtype.val hz
      have ht : z.2 ≠ 0 := by
        intro ht
        rw [ht, pluckerBoundaryFlag_zero] at hflag
        have heq : y = w := eq_of_cellFlag_eq hflag
        exact (show MonkCover cut y w from ⟨(p, q), h, rfl⟩).ne heq
      refine ⟨z, ht, cellFlag_injective w ?_⟩
      exact (cellFlag_pluckerBoundaryCellCoordinates y p q h.1 h.values_lt z ht).trans hflag
    · rintro ⟨z, hz, hza⟩
      refine ⟨z, Subtype.ext ?_⟩
      change pluckerBoundaryFlag y p q h.1 z.1 z.2 = cellFlag w a.val
      exact (cellFlag_pluckerBoundaryCellCoordinates y p q h.1 h.values_lt z hz).symm.trans
        (congrArg (cellFlag w) hza)
  rw [heq] at hclosed
  exact hclosed

/-- Every flag of the cover cell in the starting pivot chart has unique nonzero transverse
coordinates. -/
theorem existsUnique_pluckerBoundary_overlap {n : ℕ} (cut : Fin (n - 1))
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (h : MonkStep cut y (p, q))
    (a : CellIndex (y * Equiv.swap p q) → ℂ)
    (hP : InBigCell y (cellFlag (y * Equiv.swap p q) a)) :
    ∃! z : (CellIndex y → ℂ) × ℂ, z.2 ≠ 0 ∧
      cellFlag (y * Equiv.swap p q) a = pluckerBoundaryFlag y p q h.1 z.1 z.2 := by
  let w := y * Equiv.swap p q
  let Ω := {b : CellIndex w → ℂ | InBigCell y (cellFlag w b)}
  let S := pluckerBoundaryCellCoordinates y p q '' {z : (CellIndex y → ℂ) × ℂ | z.2 ≠ 0}
  have hconn : IsPreconnected Ω :=
    (isPathConnected_pluckerCoverOverlap cut y p q h).isConnected.isPreconnected
  let : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hconn
  have hopen : IsOpen ((Subtype.val : Ω → _) ⁻¹' S) :=
    (isOpen_pluckerBoundaryCellImage cut y p q h).preimage continuous_subtype_val
  have hclosed : IsClosed ((Subtype.val : Ω → _) ⁻¹' S) :=
    isClosed_pluckerBoundaryImage_overlap cut y p q h
  have hnonempty : ((Subtype.val : Ω → _) ⁻¹' S).Nonempty := by
    let z : (CellIndex y → ℂ) × ℂ := (0, 1)
    have hz : z.2 ≠ 0 := by simp [z]
    have hb : InBigCell y (cellFlag w (pluckerBoundaryCellCoordinates y p q z)) :=
      (cellFlag_pluckerBoundaryCellCoordinates y p q h.1 h.values_lt z hz).symm ▸
        pluckerBoundaryFlag_inBigCell y p q h.1 z.1 z.2
    exact ⟨⟨pluckerBoundaryCellCoordinates y p q z, hb⟩, ⟨z, hz, rfl⟩⟩
  have hclopen : IsClopen ((Subtype.val : Ω → _) ⁻¹' S) := ⟨hclosed, hopen⟩
  have hall := hclopen.eq_univ hnonempty
  have ha : a ∈ S := by
    have hamem : (⟨a, hP⟩ : Ω) ∈ ((Subtype.val : Ω → _) ⁻¹' S) := by
      rw [hall]
      exact Set.mem_univ _
    exact hamem
  obtain ⟨z, hz, hza⟩ := ha
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · exact (congrArg (cellFlag w) hza).symm.trans
      (cellFlag_pluckerBoundaryCellCoordinates y p q h.1 h.values_lt z hz)
  · intro z' hz'
    apply pluckerBoundaryFlag_injective y p q h.1 h.values_lt
    exact hz'.2.symm.trans ((congrArg (cellFlag w) hza).symm.trans
      (cellFlag_pluckerBoundaryCellCoordinates y p q h.1 h.values_lt z hz))

end SchubertIntersections
