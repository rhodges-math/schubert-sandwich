import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Recovering a middle flag step from a rank jump

If the intersection of two consecutive flag steps with a fixed reference
subspace agrees, its one-dimensional jump over the preceding step recovers
the middle step by a sum and intersection.
-/

namespace FlagVarieties

open Module

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- A rank-one intersection jump recovers the intermediate member of a nested triple. -/
theorem recover_middle_step {L M U E : Submodule K V} (hLM : L ≤ M)
    (hinter : U ⊓ E = M ⊓ E) (hstep : finrank K M = finrank K L + 1)
    (hjump : finrank K ↥(M ⊓ E) = finrank K ↥(L ⊓ E) + 1) :
    M = L ⊔ (U ⊓ E) := by
  rw [hinter]
  apply (Submodule.eq_of_le_of_finrank_eq (sup_le hLM inf_le_left) ?_).symm
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq L (M ⊓ E)
  have hinf : L ⊓ (M ⊓ E) = L ⊓ E := by
    rw [← inf_assoc, inf_eq_left.mpr hLM]
  rw [hinf] at hdim
  omega

/-- Equal finite intersection dimensions identify nested intersections. -/
theorem intersection_eq_of_finrank {M U E : Submodule K V} (hMU : M ≤ U)
    (hdim : finrank K ↥(M ⊓ E) = finrank K ↥(U ⊓ E)) :
    U ⊓ E = M ⊓ E :=
  (Submodule.eq_of_le_of_finrank_eq (inf_le_inf_right E hMU) hdim).symm

end FlagVarieties
