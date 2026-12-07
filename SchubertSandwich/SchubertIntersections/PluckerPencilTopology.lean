import SchubertSandwich.SchubertIntersections.PluckerPencilProper
import SchubertSandwich.SchubertIntersections.IncidenceProper
import SchubertSandwich.SchubertIntersections.IntersectionFibers
import Mathlib.Topology.LocalAtTarget

/-! # Incidence coordinates on a fixed Plücker pencil

The pencil on the fixed flag intersection is the same topological space as
the scalar-augmented Schubert incidence with its matrix pair held fixed.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Topology

/-- Reorder the fixed-pair incidence and pencil constraints without changing the flag or scalar. -/
def pencilIncidenceHomeomorph {n : ℕ} (u v w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (A B : Matrix (Fin n) (Fin n) ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pluckerPencilSpace a b cut A B (schubertIntersectionSet u v w gh) ≃ₜ
      {q : schubertIncidence u v w × ℂ //
        q.1.val.2 = gh ∧ q.1.val.1 ∈ pluckerPencilSet a b cut A B q.2} where
  toFun z := ⟨(⟨(z.val.1, gh), z.property.1⟩, z.val.2), rfl, z.property.2⟩
  invFun z := ⟨(z.val.1.val.1, z.val.2), by
    have h := z.val.1.property
    change (z.val.1.val.1, z.val.1.val.2) ∈ schubertIncidence u v w at h
    rw [z.property.1] at h
    exact h, z.property.2⟩
  left_inv z := by apply Subtype.ext; rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext rfl z.property.1.symm
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The incidence presentation of a pencil point keeps its scalar coordinate. -/
@[simp] theorem pencilIncidenceHomeomorph_scalar {n : ℕ}
    (u v w a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (z : pluckerPencilSpace a b cut A B (schubertIntersectionSet u v w gh)) :
    (pencilIncidenceHomeomorph u v w a b cut A B gh z).val.2 =
      pluckerPencilProjection a b cut A B (schubertIntersectionSet u v w gh) z := rfl

end SchubertIntersections
