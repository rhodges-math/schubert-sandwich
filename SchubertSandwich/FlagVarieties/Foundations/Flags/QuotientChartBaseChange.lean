import SchubertSandwich.FlagVarieties.Foundations.Flags.QuotientChart
import SchubertSandwich.FlagVarieties.Foundations.Flags.BaseChangeImages
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Base change of normalized quotient charts

The kernel of `[id C]` is the graph of `-C`. Tensoring its image
and transporting by the canonical product equivalence gives the kernel
of `[id (C.baseChange B)]`. No flatness or projectivity assumption is needed.
These are module identities; chart coverage is `Flags/CoordinateChartCover.lean`.
-/

namespace FlagVarieties.Foundations.QuotientCharts

open TensorProduct

variable {R U V : Type*} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

/-- The graph parametrization of the normalized kernel. -/
def kernelGraph (C : V →ₗ[R] U) : V →ₗ[R] (U × V) :=
  (-C).prod LinearMap.id

/-- The kernel graph sends a vector to its negative image paired with itself. -/
@[simp] theorem kernelGraph_apply (C : V →ₗ[R] U) (v : V) :
    kernelGraph C v = (-C v, v) := rfl

/-- The normalized-map kernel equals the range of its graph parametrization. -/
theorem normalizedMap_ker_eq_range (C : V →ₗ[R] U) :
    LinearMap.ker (normalizedMap C) = LinearMap.range (kernelGraph C) := by
  ext x
  rw [mem_normalizedMap_ker, LinearMap.mem_range]
  constructor
  · intro h
    exact ⟨x.2, Prod.ext h.symm rfl⟩
  · rintro ⟨v, hv⟩
    rw [← hv]
    rfl

variable (B : Type*) [CommRing B] [Algebra R B]

/-- The normalized quotient map commutes with scalar extension. -/
theorem normalizedMap_baseChange (C : V →ₗ[R] U) :
    (normalizedMap C).baseChange B =
      (normalizedMap (C.baseChange B)).comp
        (TensorProduct.prodRight R B B U V).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro b x
  simp [normalizedMap_apply, tmul_add]


end FlagVarieties.Foundations.QuotientCharts
