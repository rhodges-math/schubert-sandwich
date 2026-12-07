import SchubertSandwich.PolynomialSystems.Elimination.CompactAffineRoots
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # The root projection over the open parameter set -/

namespace PolynomialSystems

open MvPolynomial Set

variable {σ ι : Type*} [Fintype σ]

/-- The graph of affine roots over a parameter set. -/
def affineRootGraph (f : ℂ → ι → MvPolynomial σ ℂ) (U : Set ℂ) :
    Set (ℂ × (σ → ℂ)) := {z | z.1 ∈ U ∧ ∀ i, aeval z.2 (f z.1 i) = 0}

/-- Project an affine root to its parameter. -/
def affineRootProjection (f : ℂ → ι → MvPolynomial σ ℂ) (U : Set ℂ) :
    affineRootGraph f U → U := fun z => ⟨z.val.1, z.property.1⟩

/-- The graph projection over a parameter set with no roots at infinity is proper. -/
theorem affineRootProjection_proper (f : ℂ → ι → MvPolynomial σ ℂ) (d : ι → ℕ)
    {U : Set ℂ} (hdegree : ∀ t i, (f t i).totalDegree ≤ d i)
    (hcontinuous : ∀ i, Continuous (fun z : ℂ × (Option σ → ℂ) =>
      aeval z.2 (homogenizeAt (d i) (f z.1 i))))
    (hinfinity : ∀ t ∈ U, ∀ v : Option σ → ℂ, v none = 0 →
      (∀ i, aeval v (homogenizeAt (d i) (f t i)) = 0) → v = 0) :
    IsProperMap (affineRootProjection f U) := by
  refine isProperMap_iff_isCompact_preimage.mpr
    ⟨(continuous_fst.comp continuous_subtype_val).subtype_mk _, fun C hC => ?_⟩
  let C' : Set ℂ := Subtype.val '' C
  have hC' : IsCompact C' := hC.image continuous_subtype_val
  have hCU : C' ⊆ U := by
    rintro t ⟨t', _, rfl⟩
    exact t'.property
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' (affineRootProjection f U ⁻¹' C) = affineRootGraph f C' := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨affineRootProjection f U z, hz, rfl⟩, z.property.2⟩
    · rintro ⟨ht, hx⟩
      obtain ⟨z, hz, hze⟩ := ht
      let root : affineRootGraph f U := ⟨x, hCU ⟨z, hz, hze⟩, hx⟩
      refine ⟨root, ?_, rfl⟩
      have hproj : affineRootProjection f U root = z := Subtype.ext hze.symm
      exact show affineRootProjection f U root ∈ C from hproj.symm ▸ hz
  rw [he]
  exact isCompact_affine_roots C' hC' f d hdegree hcontinuous
    fun t ht v hv hz => hinfinity t (hCU ht) v hv hz

/-- A graph projection fiber is equivalent to the corresponding affine root set. -/
def affineRootFiberEquiv (f : ℂ → ι → MvPolynomial σ ℂ) (U : Set ℂ) (t : U) :
    (affineRootProjection f U ⁻¹' {t}) ≃ {x : σ → ℂ | ∀ i, aeval x (f t.val i) = 0} where
  toFun z := ⟨z.val.val.2, fun i => by
    have ht : z.val.val.1 = t.val := congrArg Subtype.val (mem_singleton_iff.mp z.property)
    exact ht ▸ z.val.property.2 i⟩
  invFun x := ⟨⟨(t.val, x.val), t.property, x.property⟩, rfl⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    have ht : z.val.val.1 = t.val := congrArg Subtype.val (mem_singleton_iff.mp z.property)
    exact Prod.ext ht.symm rfl
  right_inv x := Subtype.ext rfl

end PolynomialSystems
