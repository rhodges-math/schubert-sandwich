import SchubertSandwich.FlagVarieties.Foundations.Flags.Ring

/-!
# Coordinate transport of the existing ring flag

Each transported step is the image under a linear equivalence.
Its quotient is identified with the original quotient by Mathlib's
`Submodule.Quotient.equiv`; this preserves finite projectivity and stalk rank.
-/

namespace FlagVarieties.Foundations.RingFlag

universe u v w z

variable {R : Type u} [CommRing R]
  {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N]
  {P : Type z} [AddCommGroup P] [Module R P] {n : ℕ}

/-- Transport an existing ring flag along a linear equivalence. -/
noncomputable def transport (F : RingFlag R M n) (e : M ≃ₗ[R] N) : RingFlag R N n where
  step j :=
    { toSubmodule := (F.step j).toSubmodule.map e.toLinearMap
      finite_quotient := Module.Finite.equiv (Submodule.Quotient.equiv _ _ e rfl)
      projective_quotient := Module.Projective.of_equiv (Submodule.Quotient.equiv _ _ e rfl)
      rankAtStalk_eq p := by
        have h := congrFun (Module.rankAtStalk_eq_of_equiv
          (Submodule.Quotient.equiv (F.step j).toSubmodule _ e rfl)) p
        exact h.symm.trans ((F.step j).rankAtStalk_eq p) }
  step_mono := fun _ _ hij => Submodule.map_mono (F.step_le_step hij)
  step_zero := by simp [F.step_zero]
  step_last := by
    change (Submodule.orderIsoMapComap e) (F.step (Fin.last n)).toSubmodule = ⊤
    rw [F.step_last, (Submodule.orderIsoMapComap e).map_top]

/-- Linear transport maps each underlying Grassmannian submodule of a ring flag. -/
@[simp] theorem transport_step (F : RingFlag R M n) (e : M ≃ₗ[R] N) (j : Fin (n + 1)) :
    ((transport F e).step j).toSubmodule = (F.step j).toSubmodule.map e.toLinearMap := rfl


/-- Identity transport fixes a ring flag. -/
@[simp] theorem transport_refl (F : RingFlag R M n) :
    transport F (LinearEquiv.refl R M) = F := by
  apply RingFlag.ext
  intro j
  simp

/-- Successive transports of ring flags compose the linear equivalences. -/
theorem transport_trans (F : RingFlag R M n) (e : M ≃ₗ[R] N) (f : N ≃ₗ[R] P) :
    transport (transport F e) f = transport F (e.trans f) := by
  apply RingFlag.ext
  intro j
  exact (Submodule.map_comp e.toLinearMap f.toLinearMap (F.step j).toSubmodule).symm


section Field

open Schubert.Geometry

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]


/-- Ring transport recovers the existing coordinate transport of field flags. -/
theorem toFieldFlag_transport (F : RingFlag K (CoordinateSpace K n) n)
    (e : CoordinateSpace K n ≃ₗ[K] CoordinateSpace K n) :
    toFieldFlag (transport F e) = FieldFlags.transport (toFieldFlag F) e := by
  apply FieldFlags.flag_ext
  rfl


end Field
end FlagVarieties.Foundations.RingFlag
