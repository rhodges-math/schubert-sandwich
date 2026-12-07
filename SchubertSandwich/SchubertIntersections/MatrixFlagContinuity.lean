import SchubertSandwich.SchubertIntersections.MatrixFlags

/-!
# Continuity of complex matrix flags

Continuous Gram–Schmidt orthonormalization preserves every initial column span.
The existing coordinate flag of an invertible matrix therefore varies continuously
in the compact analytic topology on complex flags.

## Main results

* `unitaryFlag_orthonormalFrame_basis` identifies the flag after normalization.
* `continuous_matrixFlag` gives continuity on the complex general linear group.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.Geometry FlagVarieties FlagVarieties.Foundations

/-- Orthonormalization of a basis preserves its complete flag of initial spans. -/
theorem unitaryFlag_orthonormalFrame_basis {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    unitaryFlag (orthonormalFrame ⟨fun i => b i, b.linearIndependent⟩) =
      CompleteFlag.ofBasis (b.map (EuclideanSpace.equiv (Fin n) ℂ).toLinearEquiv) := by
  let o := InnerProductSpace.gramSchmidtOrthonormalBasis
    (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin n)) (ι := Fin n)
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin n)) b
  have hframe : orthonormalFrame ⟨fun i => b i, b.linearIndependent⟩ =
      ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix o,
        (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary o⟩ := by
    apply Subtype.ext
    exact gramMatrix_eq_toMatrix b b.linearIndependent
  rw [hframe, unitaryFlag_orthonormalBasis]
  apply CompleteFlag.ext
  intro j
  change (o.toBasis.map _).flag j = (b.map _).flag j
  rw [Module.Basis.flag_map, Module.Basis.flag_map]
  congr 1
  exact InnerProductSpace.gramSchmidtOrthonormalBasis_flag b j

/-- Normalizing the column frame does not change the complete flag of an invertible matrix. -/
theorem unitaryFlag_orthonormalFrame_column {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    unitaryFlag (orthonormalFrame (columnFrame g)) =
      CompleteFlag.ofBasis (columnBasis g) := by
  let L := (EuclideanSpace.equiv (Fin n) ℂ).symm.toLinearEquiv
  let b := (columnBasis g).map L
  have hframe : columnFrame g = ⟨fun i => b i, b.linearIndependent⟩ := by
    apply Subtype.ext
    funext i
    simp only [b, Module.Basis.map_apply, columnBasis_apply, columnFrame_apply]
    rfl
  rw [hframe, unitaryFlag_orthonormalFrame_basis]
  congr 1

/-- The coordinate flag map on the complex general linear group is continuous. -/
theorem continuous_matrixFlag (n : ℕ) :
    Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
      matrixFlag (g : Matrix (Fin n) (Fin n) ℂ)
        ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) := by
  have h := (continuous_matrixFlag_unitary n).comp
    (continuous_orthonormalFrame.comp (continuous_columnFrame n))
  apply h.congr
  intro g
  apply (fieldFlagHomeomorph n).injective
  change RingFlag.toFieldFlag _ = RingFlag.toFieldFlag _
  simp only [Function.comp_apply]
  rw [toFieldFlag_matrix_unitary, unitaryFlag_orthonormalFrame_column,
    toFieldFlag_matrixFlag]

/-- A unitary matrix depends continuously on its image in the matrix general linear group. -/
theorem continuous_unitary_toUnits (n : ℕ) :
    Continuous (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →
      Matrix.GeneralLinearGroup (Fin n) ℂ) := by
  exact Continuous.of_coeHom_comp (f := Unitary.toUnits) continuous_subtype_val

/-- The general linear coordinate flag projection is a quotient map. -/
theorem isQuotientMap_matrixFlag (n : ℕ) :
    Topology.IsQuotientMap (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
      matrixFlag (g : Matrix (Fin n) (Fin n) ℂ)
        ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) := by
  apply Topology.IsQuotientMap.of_comp (continuous_unitary_toUnits n) (continuous_matrixFlag n)
  exact (isOpenQuotientMap_matrixFlag_unitary n).isQuotientMap

/-- A continuous family of invertible complex matrices is continuous as a family of units. -/
theorem continuous_matrixUnits_of_continuous {X : Type*} [TopologicalSpace X] {n : ℕ}
    (M : X → Matrix (Fin n) (Fin n) ℂ) (hM : Continuous M)
    (hdet : ∀ x, IsUnit (M x).det) :
    Continuous (fun x => Matrix.GeneralLinearGroup.mk'' (M x) (hdet x)) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact hM
  · change Continuous (fun x => (M x)⁻¹)
    apply continuous_iff_continuousAt.mpr
    intro x
    have hinv : ContinuousAt Ring.inverse (M x).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hdet x).ne_zero
    exact (continuousAt_matrix_inv (M x) hinv).comp hM.continuousAt

/-- A continuous family of invertible complex matrices has a continuous family of flags. -/
theorem continuous_matrixFlag_of_continuous {X : Type*} [TopologicalSpace X] {n : ℕ}
    (M : X → Matrix (Fin n) (Fin n) ℂ) (hM : Continuous M)
    (hdet : ∀ x, IsUnit (M x).det) :
    Continuous (fun x => matrixFlag (M x) (hdet x)) := by
  have h := (continuous_matrixFlag n).comp (continuous_matrixUnits_of_continuous M hM hdet)
  apply h.congr
  intro x
  rfl

end SchubertIntersections
