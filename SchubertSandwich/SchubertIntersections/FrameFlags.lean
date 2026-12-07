import SchubertSandwich.SchubertIntersections.OrthogonalFlags
import SchubertSandwich.SchubertIntersections.CompactUnitary

/-!
# Unitary frames of complete flags

Initial column spans of a unitary matrix form a complete flag.
Every complete complex flag has such a frame by Gram–Schmidt.

## Main definitions

* `unitaryFlag` records the complete flag of a unitary frame.

## Main results

* `unitaryFlag_surjective` gives a unitary frame for every complete complex flag.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.Geometry
open scoped Matrix

/-- The flag of initial column spans of a unitary matrix. -/
def unitaryFlag {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : CompleteFlag ℂ n :=
  CompleteFlag.ofBasis ((Pi.basisFun ℂ (Fin n)).map (Matrix.UnitaryGroup.toLinearEquiv U))

/-- Each step of a unitary flag is the image of the corresponding coordinate subspace. -/
theorem unitaryFlag_step {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (j : Fin (n + 1)) :
    (unitaryFlag U).step j =
      ((Pi.basisFun ℂ (Fin n)).flag j).map (Matrix.UnitaryGroup.toLinearEquiv U).toLinearMap :=
  Module.Basis.flag_map _ _ _

/-- At every natural index, a frame flag is the image of the initial coordinate span. -/
theorem unitaryFlag_stepNat {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (m : ℕ) :
    (unitaryFlag U).stepNat m =
      (FlagVarieties.stdSpan ℂ n m).map (Matrix.toLin' (U : Matrix (Fin n) (Fin n) ℂ)) := by
  rw [CompleteFlag.stepNat, unitaryFlag_step]
  have hindex : {i : Fin n | i.val < min m n} = {i : Fin n | i.val < m} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    omega
  change (Submodule.span ℂ ((Pi.basisFun ℂ (Fin n)) '' {i : Fin n | i.val < min m n})).map
      (Matrix.toLin' (U : Matrix (Fin n) (Fin n) ℂ)) = _
  rw [hindex]
  rfl

/-- The unitary coordinate matrix of an orthonormal basis has that basis's initial spans. -/
theorem unitaryFlag_orthonormalBasis {n : ℕ}
    (o : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    unitaryFlag ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix o,
      (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary o⟩ =
      CompleteFlag.ofBasis (o.toBasis.map (EuclideanSpace.equiv (Fin n) ℂ).toLinearEquiv) := by
  let U : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix o,
      (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary o⟩
  have hcolumns : (Pi.basisFun ℂ (Fin n)).map (Matrix.UnitaryGroup.toLinearEquiv U) =
      o.toBasis.map (EuclideanSpace.equiv (Fin n) ℂ).toLinearEquiv := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp only [Module.Basis.map_apply, Pi.basisFun_apply]
    ext j
    change (↑U *ᵥ Pi.single i 1) j = o i j
    rw [Matrix.mulVec_single_one]
    rfl
  exact congrArg CompleteFlag.ofBasis hcolumns

/-- Every complete complex flag admits a unitary frame. -/
theorem unitaryFlag_surjective (n : ℕ) :
    Function.Surjective (unitaryFlag (n := n)) := by
  intro F
  obtain ⟨b, hb⟩ := exists_basis_flag F
  let L := (EuclideanSpace.equiv (Fin n) ℂ).symm.toLinearEquiv
  obtain ⟨o, ho⟩ := exists_orthonormalBasis_flag (b.map L)
  let U : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix o,
      (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary o⟩
  have hbback : (b.map L).map L.symm = b := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp only [Module.Basis.map_apply]
    exact L.symm_apply_apply (b i)
  refine ⟨U, ?_⟩
  rw [show unitaryFlag U = CompleteFlag.ofBasis (o.toBasis.map L.symm) from
    unitaryFlag_orthonormalBasis o]
  apply CompleteFlag.ext
  intro j
  change (o.toBasis.map L.symm).flag j = F.step j
  rw [Module.Basis.flag_map, ho j, ← Module.Basis.flag_map, hbback]
  exact hb j

end SchubertIntersections
