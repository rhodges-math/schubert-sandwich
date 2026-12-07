import SchubertSandwich.FlagVarieties.Foundations.Flags.RingBasisFlag
import SchubertSandwich.FlagVarieties.Foundations.Schemes.FlagCoordinateBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Scalar extension of a basis flag in its original coordinates -/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts

open Module TensorProduct

universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}

/-- Extend every basis column by the given coefficient map. -/
def coordinateBasisBaseChange (b : Basis (Fin n) A (Fin n → A)) :
    Basis (Fin n) B (Fin n → B) :=
  (b.baseChange B).map (TensorProduct.piScalarRight A B B (Fin n))

/-- Scalar extension of a coordinate basis applies the algebra map to each basis entry. -/
@[simp] theorem coordinateBasisBaseChange_apply
    (b : Basis (Fin n) A (Fin n → A)) (i j : Fin n) :
    coordinateBasisBaseChange (B := B) b i j = algebraMap A B (b i j) := by
  simp [coordinateBasisBaseChange, TensorProduct.piScalarRight_apply, Algebra.smul_def]

/-- Arbitrary scalar extension carries a prefix span to the same prefix of
the extended columns. No flatness or nontriviality assumption is needed. -/
theorem coordinateRingFlagBaseChange_ofBasis
    (b : Basis (Fin n) A (Fin n → A)) :
    coordinateRingFlagBaseChange (B := B) (RingFlag.ofBasis b) =
      RingFlag.ofBasis (coordinateBasisBaseChange (B := B) b) := by
  apply RingFlag.ext
  intro j
  rw [coordinateRingFlagBaseChange_step, CoordinateGrassmannian.baseChange_submodule,
    RingFlag.ofBasis_step_span, RingFlag.ofBasis_step_span,
    Submodule.baseChange_span, Submodule.map_span]
  congr 1
  rw [Set.image_image, Set.image_image]
  congr 1
  funext i
  ext t
  simp [coordinateBasisBaseChange_apply, TensorProduct.piScalarRight_apply, Algebra.smul_def]


end FlagVarieties.Foundations.QuotientCharts
