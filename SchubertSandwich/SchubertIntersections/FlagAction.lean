import SchubertSandwich.SchubertIntersections.MatrixFlagContinuity
import SchubertSandwich.FlagVarieties.Schubert.Preimage

/-!
# Continuous matrix transport of analytic flags

Matrix multiplication transports the initial column spans. Its continuity
descends from unitary representatives through the open flag quotient.

## Main results

* `continuous_flagTransport` gives joint continuity of invertible-matrix transport.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties FlagVarieties.Foundations Matrix

/-- Transport an analytic coordinate flag by an invertible matrix. -/
def flagTransport (n : ℕ)
    (gP : Matrix.GeneralLinearGroup (Fin n) ℂ × CoordinateFlag ℂ n) : CoordinateFlag ℂ n :=
  gP.2.transport ((gP.1 : Matrix (Fin n) (Fin n) ℂ).toLinearEquiv' gP.1.isUnit.invertible)

/-- Invertible-matrix transport of a complex analytic flag is jointly continuous. -/
theorem continuous_flagTransport (n : ℕ) :
    Continuous (flagTransport n) := by
  have hid : IsOpenQuotientMap (id : Matrix.GeneralLinearGroup (Fin n) ℂ →
      Matrix.GeneralLinearGroup (Fin n) ℂ) := IsOpenQuotientMap.id
  have hq := hid.prodMap (isOpenQuotientMap_matrixFlag_unitary n)
  apply hq.continuous_comp_iff.mp
  have hmul : Continuous (fun gU : Matrix.GeneralLinearGroup (Fin n) ℂ ×
      Matrix.unitaryGroup (Fin n) ℂ => gU.1 * Unitary.toUnits gU.2) :=
    continuous_fst.mul ((continuous_unitary_toUnits n).comp continuous_snd)
  have h := (continuous_matrixFlag n).comp hmul
  apply h.congr
  intro gU
  let g := gU.1
  let h := Unitary.toUnits gU.2
  exact (matrixFlag_transport (h : Matrix (Fin n) (Fin n) ℂ)
    (g : Matrix (Fin n) (Fin n) ℂ)
    ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)
    ((Matrix.isUnit_iff_isUnit_det _).mp (g * h).isUnit)
    ((g : Matrix (Fin n) (Fin n) ℂ).toLinearEquiv' g.isUnit.invertible) rfl).symm

/-- The identity matrix fixes every coordinate flag. -/
@[simp] theorem flagTransport_one {n : ℕ} (P : CoordinateFlag ℂ n) :
    flagTransport n (1, P) = P := by
  unfold flagTransport
  have he : (1 : Matrix (Fin n) (Fin n) ℂ).toLinearEquiv'
      (1 : Matrix.GeneralLinearGroup (Fin n) ℂ).isUnit.invertible =
      LinearEquiv.refl ℂ (Fin n → ℂ) := by
    ext x i
    change ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) i = x i
    rw [Matrix.one_mulVec]
  change P.transport ((1 : Matrix (Fin n) (Fin n) ℂ).toLinearEquiv'
    (1 : Matrix.GeneralLinearGroup (Fin n) ℂ).isUnit.invertible) = P
  rw [he, RingFlag.transport_refl]

/-- Matrix multiplication acts on coordinate flags in its usual left-action order. -/
theorem flagTransport_mul {n : ℕ} (g h : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (P : CoordinateFlag ℂ n) :
    flagTransport n (g * h, P) = flagTransport n (g, flagTransport n (h, P)) := by
  unfold flagTransport
  rw [RingFlag.transport_trans]
  congr 1
  ext x i
  change (((g * h).val : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) i =
    (g.val *ᵥ (h.val *ᵥ x)) i
  exact congrFun (Matrix.mulVec_mulVec x g.val h.val).symm i

/-- A matrix and its inverse transport a flag back to itself. -/
@[simp] theorem flagTransport_inv_mul {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (P : CoordinateFlag ℂ n) : flagTransport n (g⁻¹, flagTransport n (g, P)) = P := by
  rw [← flagTransport_mul, inv_mul_cancel, flagTransport_one]

/-- A matrix transports an inverse-translated flag back to itself. -/
@[simp] theorem flagTransport_mul_inv {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (P : CoordinateFlag ℂ n) : flagTransport n (g, flagTransport n (g⁻¹, P)) = P := by
  rw [← flagTransport_mul, mul_inv_cancel, flagTransport_one]
end SchubertIntersections
