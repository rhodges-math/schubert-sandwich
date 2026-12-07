import SchubertSandwich.SchubertIntersections.CellIncidenceCoordinates
import SchubertSandwich.SchubertIntersections.CellEmbedding

/-!
# Analytic topology of open incidence coordinates

The unique cell/Borel coordinates give a homeomorphism onto the open
incidence. Continuity of its inverse follows from the affine cell embeddings
and the explicit relative-frame formula for the Borel factors.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

/-- The product of the five coordinate factors of open incidence. -/
abbrev CellIncidenceProduct {n : ℕ} (u v w : Equiv.Perm (Fin n)) :=
  (CellIndex u → ℂ) × (CellIndex v → ℂ) × (CellIndex w → ℂ) ×
    UpperUnits n ℂ × UpperUnits n ℂ

/-- List the fields of the incidence coordinate structure in their product order. -/
def cellIncidenceProductEquiv {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    CellIncidenceCoordinates u v w ≃ CellIncidenceProduct u v w where
  toFun c := (c.first, c.second, c.third, c.secondBorel, c.thirdBorel)
  invFun c := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv c := rfl

/-- Incidence coordinate structures have the product topology of their five fields. -/
instance {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    TopologicalSpace (CellIncidenceCoordinates u v w) :=
  TopologicalSpace.induced (cellIncidenceProductEquiv u v w) inferInstance

/-- The structure and product presentations have the same topology. -/
def cellIncidenceProductHomeomorph {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    CellIncidenceCoordinates u v w ≃ₜ CellIncidenceProduct u v w :=
  Equiv.toHomeomorphOfIsInducing (cellIncidenceProductEquiv u v w)
    (Topology.IsInducing.induced _)

/-- All five fields of the coordinate structure are continuous. -/
theorem continuous_cellIncidenceFields {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Continuous (fun c : CellIncidenceCoordinates u v w => c.first) ∧
    Continuous (fun c : CellIncidenceCoordinates u v w => c.second) ∧
    Continuous (fun c : CellIncidenceCoordinates u v w => c.third) ∧
    Continuous (fun c : CellIncidenceCoordinates u v w => c.secondBorel) ∧
    Continuous (fun c : CellIncidenceCoordinates u v w => c.thirdBorel) := by
  have h := (cellIncidenceProductHomeomorph u v w).continuous
  change Continuous (fun c : CellIncidenceCoordinates u v w =>
    (c.first, c.second, c.third, c.secondBorel, c.thirdBorel)) at h
  exact ⟨h.fst, h.snd.fst, h.snd.snd.fst, h.snd.snd.snd.fst, h.snd.snd.snd.snd⟩

/-- The explicit pair of translating matrices varies continuously in cell/Borel coordinates. -/
theorem continuous_cellIncidenceParameters {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Continuous (cellIncidenceParameters (u := u) (v := v) (w := w)) := by
  obtain ⟨h₁, h₂, h₃, hb₂, hb₃⟩ := continuous_cellIncidenceFields u v w
  exact (((continuous_cellFrame u).comp h₁).mul
    (continuous_subtype_val.comp hb₂) |>.mul ((continuous_cellFrame v).comp h₂).inv).prodMk
    (((continuous_cellFrame u).comp h₁).mul
    (continuous_subtype_val.comp hb₃) |>.mul ((continuous_cellFrame w).comp h₃).inv)

/-- The parametrization into the open incidence is continuous. -/
theorem continuous_cellIncidencePoint {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Continuous (cellIncidencePoint (u := u) (v := v) (w := w)) := by
  apply Continuous.subtype_mk
  exact ((continuous_cellFlag u).comp (continuous_cellIncidenceFields u v w).1).prodMk
    (continuous_cellIncidenceParameters u v w)

/-- The first inverse-translated flag is continuous on open incidence. -/
theorem continuous_openIncidenceSecondFlag {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Continuous (openIncidenceSecondFlag (u := u) (v := v) (w := w)) :=
  (continuous_inverseTranslateSecond n).comp continuous_subtype_val

/-- The second inverse-translated flag is continuous on open incidence. -/
theorem continuous_openIncidenceThirdFlag {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Continuous (openIncidenceThirdFlag (u := u) (v := v) (w := w)) :=
  (continuous_inverseTranslateThird n).comp continuous_subtype_val

/-- The inverse of the unique cell/Borel parametrization is continuous. -/
theorem cellIncidenceCoordinatesEquiv.continuous_symm {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) :
    Continuous (cellIncidenceCoordinatesEquiv u v w).symm := by
  let e := cellIncidenceCoordinatesEquiv u v w
  have hpoint (q : openCellIncidence u v w) : cellIncidencePoint (e.symm q) = q :=
    e.apply_symm_apply q
  have h₁ : Continuous (fun q : openCellIncidence u v w => (e.symm q).first) := by
    apply (isEmbedding_cellFlag u).continuous_iff.mpr
    have heq : (cellFlag u) ∘ (fun q : openCellIncidence u v w => (e.symm q).first) =
        fun q => q.val.1 := by
      funext q
      exact congrArg (fun q => q.val.1) (hpoint q)
    rw [heq]
    exact continuous_fst.comp continuous_subtype_val
  have h₂ : Continuous (fun q : openCellIncidence u v w => (e.symm q).second) := by
    apply (isEmbedding_cellFlag v).continuous_iff.mpr
    have heq : (cellFlag v) ∘ (fun q : openCellIncidence u v w => (e.symm q).second) =
        openIncidenceSecondFlag := by
      funext q
      exact (cellIncidencePoint_secondFlag (e.symm q)).symm.trans
        (congrArg openIncidenceSecondFlag (hpoint q))
    rw [heq]
    exact continuous_openIncidenceSecondFlag u v w
  have h₃ : Continuous (fun q : openCellIncidence u v w => (e.symm q).third) := by
    apply (isEmbedding_cellFlag w).continuous_iff.mpr
    have heq : (cellFlag w) ∘ (fun q : openCellIncidence u v w => (e.symm q).third) =
        openIncidenceThirdFlag := by
      funext q
      exact (cellIncidencePoint_thirdFlag (e.symm q)).symm.trans
        (congrArg openIncidenceThirdFlag (hpoint q))
    rw [heq]
    exact continuous_openIncidenceThirdFlag u v w
  have hb₂ : Continuous (fun q : openCellIncidence u v w => (e.symm q).secondBorel) := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    have heq : (fun q : openCellIncidence u v w => (e.symm q).secondBorel.val) =
        fun q => (cellFrame u (e.symm q).first)⁻¹ * q.val.2.1 *
          cellFrame v (e.symm q).second := by
      funext q
      have hh := congrArg (fun q : openCellIncidence u v w => q.val.2.1) (hpoint q)
      have hr := congrArg (fun g => (cellFrame u (e.symm q).first)⁻¹ * g *
        cellFrame v (e.symm q).second) hh
      exact (cellIncidenceParameters_relative_second (e.symm q)).symm.trans hr
    change Continuous (fun q : openCellIncidence u v w => (e.symm q).secondBorel.val)
    rw [heq]
    exact (((continuous_cellFrame u).comp h₁).inv.mul
      (continuous_snd.fst.comp continuous_subtype_val)).mul ((continuous_cellFrame v).comp h₂)
  have hb₃ : Continuous (fun q : openCellIncidence u v w => (e.symm q).thirdBorel) := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    have heq : (fun q : openCellIncidence u v w => (e.symm q).thirdBorel.val) =
        fun q => (cellFrame u (e.symm q).first)⁻¹ * q.val.2.2 *
          cellFrame w (e.symm q).third := by
      funext q
      have hh := congrArg (fun q : openCellIncidence u v w => q.val.2.2) (hpoint q)
      have hr := congrArg (fun g => (cellFrame u (e.symm q).first)⁻¹ * g *
        cellFrame w (e.symm q).third) hh
      exact (cellIncidenceParameters_relative_third (e.symm q)).symm.trans hr
    change Continuous (fun q : openCellIncidence u v w => (e.symm q).thirdBorel.val)
    rw [heq]
    exact (((continuous_cellFrame u).comp h₁).inv.mul
      (continuous_snd.snd.comp continuous_subtype_val)).mul ((continuous_cellFrame w).comp h₃)
  apply (cellIncidenceProductHomeomorph u v w).isEmbedding.continuous_iff.mpr
  exact h₁.prodMk (h₂.prodMk (h₃.prodMk (hb₂.prodMk hb₃)))

/-- Global cell/Borel coordinates are a homeomorphism onto the open incidence. -/
def cellIncidenceCoordinatesHomeomorph {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    CellIncidenceCoordinates u v w ≃ₜ openCellIncidence u v w where
  toEquiv := cellIncidenceCoordinatesEquiv u v w
  continuous_toFun := continuous_cellIncidencePoint u v w
  continuous_invFun := cellIncidenceCoordinatesEquiv.continuous_symm u v w

end SchubertIntersections
