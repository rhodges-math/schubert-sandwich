import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Sigma.Basic

/-! # Restricting a bijection to its blocks -/

namespace Permanents

variable {Z E : Type*} {P S R : Z → Type*}

private def fiberValue (f : (Σ z, R z) ≃ Σ z, S z)
    (h : ∀ x, (f x).1 = x.1) (z : Z) (x : R z) : S z :=
  cast (congrArg S (h ⟨z, x⟩)) (f ⟨z, x⟩).2

private theorem fiberValue_mk (f : (Σ z, R z) ≃ Σ z, S z)
    (h : ∀ x, (f x).1 = x.1) (z : Z) (x : R z) :
    (⟨z, fiberValue f h z x⟩ : Sigma S) = f ⟨z, x⟩ := by
  have hz := h ⟨z, x⟩
  change (⟨z, cast (congrArg S hz) (f ⟨z, x⟩).2⟩ : Sigma S) = f ⟨z, x⟩
  revert hz
  generalize f ⟨z, x⟩ = y
  rcases y with ⟨i, y⟩
  intro hi
  change i = z at hi
  subst i
  rfl

/-- A bijection preserving each block restricts to a bijection on that block. -/
noncomputable def blockFiberEquiv (f : (Σ z, R z) ≃ Σ z, S z)
    (h : ∀ x, (f x).1 = x.1) (z : Z) : R z ≃ S z :=
  Equiv.ofBijective (fiberValue f h z) (by
    constructor
    · intro x y hxy
      have hf := (fiberValue_mk f h z x).symm.trans
        ((congrArg (Sigma.mk z) hxy).trans (fiberValue_mk f h z y))
      exact eq_of_heq (Sigma.mk.inj_iff.mp (f.injective hf)).2
    · intro y
      obtain ⟨⟨i, x⟩, hx⟩ := f.surjective ⟨z, y⟩
      have hi : i = z := (h ⟨i, x⟩).symm.trans (congrArg Sigma.fst hx)
      subst i
      exact ⟨x, eq_of_heq (Sigma.mk.inj_iff.mp ((fiberValue_mk f h z x).trans hx)).2⟩)

/-- The image of a row under the restricted bijection is its unchanged global image. -/
theorem blockFiberEquiv_mk (f : (Σ z, R z) ≃ Σ z, S z)
    (h : ∀ x, (f x).1 = x.1) (z : Z) (x : R z) :
    (⟨z, blockFiberEquiv f h z x⟩ : Sigma S) = f ⟨z, x⟩ :=
  fiberValue_mk f h z x

end Permanents
