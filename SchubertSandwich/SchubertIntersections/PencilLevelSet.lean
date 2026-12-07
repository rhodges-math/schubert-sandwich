import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Restricting a local coordinate chart to a fixed first coordinate -/

namespace SchubertIntersections

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

private noncomputable def restrictChart {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph E Y) {D : E → Prop} (base : Subtype D)
    (insert : F → Y) (drop : Y → F) (hcont : Continuous insert) (hdrop : Continuous drop)
    (hinsert : ∀ x : Subtype D, insert (drop (e x.val)) = e x.val)
    (hinv : ∀ y, insert y ∈ e.target → D (e.symm (insert y)))
    (hleft : Function.LeftInverse drop insert) : OpenPartialHomeomorph (Subtype D) F := by
  classical
  let inverse (y : F) : Subtype D :=
    if hy : insert y ∈ e.target then ⟨e.symm (insert y), hinv y hy⟩ else base
  have hinverse (y : F) (hy : insert y ∈ e.target) :
      (inverse y).val = e.symm (insert y) := by
    simp only [inverse, dite_eq_left hy]
  refine
    { toPartialEquiv :=
        { toFun := fun x => drop (e x.val)
          invFun := inverse
          source := Subtype.val ⁻¹' e.source
          target := insert ⁻¹' e.target
          map_source' := ?_
          map_target' := ?_
          left_inv' := ?_
          right_inv' := ?_ }
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage hcont
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro x hx
    change insert (drop (e x.val)) ∈ e.target
    rw [hinsert x]
    exact e.map_source hx
  · intro y hy
    change (inverse y).val ∈ e.source
    rw [hinverse y hy]
    exact e.map_target hy
  · intro x hx
    have ht : insert (drop (e x.val)) ∈ e.target := by
      rw [hinsert x]
      exact e.map_source hx
    apply Subtype.ext
    change (inverse (drop (e x.val))).val = x.val
    rw [hinverse _ ht, hinsert x, e.left_inv hx]
  · intro y hy
    rw [hinverse y hy, e.right_inv hy, hleft]
  · exact hdrop.comp_continuousOn
      (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx))
  · exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr <|
      (e.continuousOn_symm.comp hcont.continuousOn (fun _ hy => hy)).congr hinverse

/-- Fixing the first output coordinate restricts a chart to its scalar section. -/
noncomputable def pencilFixedCoordinate (e : OpenPartialHomeomorph E (F × ℂ)) (a : F)
    (base : {x : E // (e x).1 = a}) : OpenPartialHomeomorph {x : E // (e x).1 = a} ℂ :=
  restrictChart e base (fun t => (a, t)) Prod.snd
    (continuous_const.prodMk continuous_id) continuous_snd
    (fun x => Prod.ext x.prop.symm rfl)
    (fun _ ht => by rw [e.right_inv ht])
    (fun _ => rfl)

/-- On the fixed-coordinate slice the chart records only the parameter. -/
theorem pencilFixedCoordinate_apply (e : OpenPartialHomeomorph E (F × ℂ)) (a : F)
    (base x : {x : E // (e x).1 = a}) :
    pencilFixedCoordinate e a base x = (e x.val).2 := rfl

/-- The fixed-coordinate chart has the original open source within the slice. -/
theorem pencilFixedCoordinate_source (e : OpenPartialHomeomorph E (F × ℂ)) (a : F)
    (base : {x : E // (e x).1 = a}) :
    (pencilFixedCoordinate e a base).source = Subtype.val ⁻¹' e.source := rfl

/-- Its target is the scalar section of the original open target. -/
theorem pencilFixedCoordinate_target (e : OpenPartialHomeomorph E (F × ℂ)) (a : F)
    (base : {x : E // (e x).1 = a}) :
    (pencilFixedCoordinate e a base).target = {t | (a, t) ∈ e.target} := rfl

end SchubertIntersections
