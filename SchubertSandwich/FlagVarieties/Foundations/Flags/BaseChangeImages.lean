import SchubertSandwich.FlagVarieties.Foundations.Flags.Ring
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Tensor images and the Grassmannian base-change kernels

Right exactness identifies the two descriptions without a flatness premise.
Scalar extension preserves sums and images.
-/

namespace FlagVarieties.Foundations

open TensorProduct AlgebraTensorModule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (B : Type*) [CommRing B] [Algebra R B]

/-- Scalar extension identifies the quotient-map kernel with the extended submodule. -/
theorem baseChange_mkQ_ker (P : Submodule R M) :
    LinearMap.ker (P.mkQ.baseChange B) = P.baseChange B := by
  ext x
  have h := SetLike.ext_iff.mp (_root_.lTensor_mkQ B P) x
  change P.mkQ.lTensor B x = 0 ↔ ∃ y, P.subtype.lTensor B y = x at h
  simpa only [LinearMap.mem_ker, Submodule.baseChange, LinearMap.mem_range,
    LinearMap.baseChange_eq_ltensor] using h

/-- The range of a linear map commutes with scalar extension. -/
theorem baseChange_range (f : M →ₗ[R] N) :
    (LinearMap.range f).baseChange B = LinearMap.range (f.baseChange B) := by
  ext x
  have h := SetLike.ext_iff.mp (LinearMap.lTensor_range B (g := f)) x
  change (∃ y, f.lTensor B y = x) ↔ ∃ y, (LinearMap.range f).subtype.lTensor B y = x at h
  simpa only [Submodule.baseChange, LinearMap.mem_range, LinearMap.baseChange_eq_ltensor] using
    h.symm

/-- Images of submodules commute with scalar extension. -/
theorem baseChange_map (P : Submodule R M) (f : M →ₗ[R] N) :
    (P.map f).baseChange B = (P.baseChange B).map (f.baseChange B) := by
  have hp : P.map f = LinearMap.range (f.comp P.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [hp, baseChange_range, LinearMap.baseChange_comp, LinearMap.range_comp]
  rfl


universe u v w

variable {S : Type u} [CommRing S] {V : Type v} [AddCommGroup V] [Module S V]
  {A : Type w} [CommRing A] [Algebra S A]
  (C : Type w) [CommRing C] [Algebra S C] [Algebra A C] [IsScalarTower S A C]


end FlagVarieties.Foundations
