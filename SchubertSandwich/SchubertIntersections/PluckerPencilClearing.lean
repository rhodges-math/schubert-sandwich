import SchubertSandwich.SchubertIntersections.PluckerPencil
import Mathlib.Tactic.Group

/-! # Polynomial clearing of the common-frame pencil

The two cell frames differ from the common frame by upper factors. Multiplying
by their two initial diagonal products clears the inverse frame characters and
gives a polynomial expression in the two cell frames and upper factors.
-/

namespace SchubertIntersections

open FlagVarieties Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The common pencil after clearing its two upper-frame characters. -/
def pluckerClearedPencil (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (M₂ M₃ U₂ U₃ : Matrix (Fin n) (Fin n) R) (t : R) : R :=
  (∏ i : Fin (cut.val + 1), U₃ (pluckerCutColumns cut i) (pluckerCutColumns cut i)) *
      pluckerCoordinate a (pluckerCutColumns cut) M₂ +
    t * (∏ i : Fin (cut.val + 1), U₂ (pluckerCutColumns cut i) (pluckerCutColumns cut i)) *
      pluckerCoordinate b (pluckerCutColumns cut) M₃

/-- The cleared expression commutes with every change of coefficient ring. -/
theorem map_pluckerClearedPencil {S : Type*} [CommRing S] (f : R →+* S)
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (M₂ M₃ U₂ U₃ : Matrix (Fin n) (Fin n) R) (t : R) :
    f (pluckerClearedPencil a b cut M₂ M₃ U₂ U₃ t) =
      pluckerClearedPencil a b cut (M₂.map f) (M₃.map f) (U₂.map f) (U₃.map f) (f t) := by
  simp only [pluckerClearedPencil, map_add, map_mul, map_prod,
    map_pluckerCoordinate, Matrix.map_apply]

/-- For cell incidence frames, multiplying the common pencil by the two diagonal characters
gives the polynomial cleared expression. -/
theorem pluckerPencil_clearing (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (F₁ F₂ F₃ : Matrix.GeneralLinearGroup (Fin n) R) (U₂ U₃ : UpperUnits n R) (t : R) :
    (∏ i : Fin (cut.val + 1), U₂.val.val (pluckerCutColumns cut i) (pluckerCutColumns cut i)) *
      (∏ i : Fin (cut.val + 1), U₃.val.val (pluckerCutColumns cut i) (pluckerCutColumns cut i)) *
        pluckerPencil a b cut ((F₁ * U₂.val * F₂⁻¹)⁻¹).val
          ((F₁ * U₃.val * F₃⁻¹)⁻¹).val t F₁.val =
      pluckerClearedPencil a b cut F₂.val F₃.val U₂.val.val U₃.val.val t := by
  let G := F₁ * U₂.val * F₂⁻¹
  let H := F₁ * U₃.val * F₃⁻¹
  have h₂ : ((G⁻¹).val * F₁.val) * U₂.val.val = F₂.val := by
    change ((G⁻¹ * F₁) * U₂.val).val = F₂.val
    apply congrArg Units.val
    dsimp only [G]
    group
  have h₃ : ((H⁻¹).val * F₁.val) * U₃.val.val = F₃.val := by
    change ((H⁻¹ * F₁) * U₃.val).val = F₃.val
    apply congrArg Units.val
    dsimp only [H]
    group
  have hc₂ := pluckerCoordinate_mul_upper a cut ((G⁻¹).val * F₁.val) U₂.val.val U₂.prop
  have hc₃ := pluckerCoordinate_mul_upper b cut ((H⁻¹).val * F₁.val) U₃.val.val U₃.prop
  rw [h₂] at hc₂
  rw [h₃] at hc₃
  change _ * _ * pluckerPencil a b cut (G⁻¹).val (H⁻¹).val t F₁.val = _
  unfold pluckerPencil pluckerClearedPencil
  rw [hc₂, hc₃]
  ring

end SchubertIntersections
