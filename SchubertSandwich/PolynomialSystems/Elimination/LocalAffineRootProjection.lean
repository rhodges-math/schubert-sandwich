import SchubertSandwich.PolynomialSystems.Elimination.ParametricResidual
import SchubertSandwich.PolynomialSystems.Elimination.AffineRootProjection
import Mathlib.Topology.IsLocalHomeomorph

/-! # Inverse-function charts for the affine root projection -/

namespace PolynomialSystems

open MvPolynomial Set

variable {σ : Type*} [Fintype σ]

/-- The graph projection is a local homeomorphism wherever all the roots are simple. -/
theorem affineRootProjection_local (F : σ → MvPolynomial σ (Polynomial ℂ)) (U : Set ℂ)
    (hsimple : ∀ t ∈ U, ∀ x, (∀ i, aeval x (specializePolynomial t (F i)) = 0) →
      IsSimpleRoot (fun i => specializePolynomial t (F i)) x) :
    IsLocalHomeomorph (affineRootProjection (fun t i => specializePolynomial t (F i)) U) := by
  classical
  let f := fun t i => specializePolynomial t (F i)
  let Z := affineRootGraph f U
  let p := affineRootProjection f U
  intro z
  have hz : IsSimpleRoot (f z.val.1) z.val.2 := hsimple _ z.property.1 _ z.property.2
  obtain ⟨D, hD⟩ := parameterResidual_hasStrictEquiv F z.val hz
  let e := hD.toOpenPartialHomeomorph (parameterResidual F)
  let place : U → ℂ × (σ → ℂ) := fun t => (t.val, 0)
  have hcplace : Continuous place := continuous_subtype_val.prodMk continuous_const
  let source : Set Z := Subtype.val ⁻¹' e.source
  let target : Set U := place ⁻¹' e.target
  have hplace (v : Z) : e v.val = place (p v) := by
    apply Prod.ext
    · rfl
    · funext i
      exact v.property.2 i
  have hmapSource (v : Z) (hv : v ∈ source) : p v ∈ target := by
    change place (p v) ∈ e.target
    rw [← hplace]
    exact e.map_source hv
  have hbelongs (t : U) (ht : t ∈ target) : e.symm (place t) ∈ Z := by
    have hright := e.right_inv ht
    have ha : (e.symm (place t)).1 = t.val := congrArg Prod.fst hright
    have hb : systemEval (f (e.symm (place t)).1) (e.symm (place t)).2 = 0 :=
      congrArg Prod.snd hright
    exact ⟨ha.symm ▸ t.property, fun i => congrFun hb i⟩
  let inv : U → Z := fun t => if ht : t ∈ target then ⟨e.symm (place t), hbelongs t ht⟩ else z
  have hinv (t : U) (ht : t ∈ target) : (inv t).val = e.symm (place t) := by
    simp only [inv, dite_eq_left ht]
  have hmapTarget (t : U) (ht : t ∈ target) : inv t ∈ source := by
    change (inv t).val ∈ e.source
    rw [hinv _ ht]
    exact e.map_target ht
  have hleft (v : Z) (hv : v ∈ source) : inv (p v) = v := by
    apply Subtype.ext
    rw [hinv _ (hmapSource _ hv), ← hplace]
    exact e.left_inv hv
  have hright (t : U) (ht : t ∈ target) : p (inv t) = t := by
    apply Subtype.ext
    change (inv t).val.1 = t.val
    rw [hinv _ ht]
    exact congrArg Prod.fst (e.right_inv ht)
  let chart : OpenPartialHomeomorph Z U :=
    { toFun := p
      invFun := inv
      source := source
      target := target
      map_source' := hmapSource
      map_target' := hmapTarget
      left_inv' := hleft
      right_inv' := hright
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage hcplace
      continuousOn_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).continuousOn
      continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        ((e.continuousOn_invFun.comp hcplace.continuousOn (fun _ ht => ht)).congr hinv) }
  exact ⟨chart, hD.mem_toOpenPartialHomeomorph_source, rfl⟩

end PolynomialSystems
