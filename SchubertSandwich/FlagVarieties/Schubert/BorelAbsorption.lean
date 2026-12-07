import SchubertSandwich.FlagVarieties.Schubert.SimpleBruhat
import SchubertSandwich.FlagVarieties.Schubert.BorelUnits
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# Passing upper triangular factors through an adjacent Bruhat representative

An invertible upper triangular factor changes the adjacent affine parameter
by a bijective affine map. The remaining right factor is upper triangular
and invertible, so the operation can be repeated along a word.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.FinPermutation
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

/-- The affine parameter induced by an invertible upper triangular left factor. -/
def borelBruhatParameter (a : AdjacentPosition n) (b : UpperUnits n K) (t : K) : K :=
  (b.val.val a.left a.left * t + b.val.val a.left a.right) / b.val.val a.right a.right

/-- Every diagonal entry of an upper invertible factor is nonzero. -/
theorem upperUnits_diag_ne_zero (b : UpperUnits n K) (i : Fin n) :
    b.val.val i i ≠ 0 :=
  (isUnit_diag_upper b.property ((Matrix.isUnit_iff_isUnit_det _).mp b.val.isUnit) i).ne_zero

/-- Clearing the changed parameter denominator recovers its affine numerator. -/
theorem borelBruhatParameter_mul (a : AdjacentPosition n) (b : UpperUnits n K) (t : K) :
    borelBruhatParameter a b t * b.val.val a.right a.right =
      b.val.val a.left a.left * t + b.val.val a.left a.right := by
  exact div_mul_cancel₀ _ (upperUnits_diag_ne_zero b a.right)

/-- The invertible residual after passing an upper factor through a signed representative. -/
def borelAbsorptionUnit (a : AdjacentPosition n) (b : UpperUnits n K) (t : K) :
    Matrix.GeneralLinearGroup (Fin n) K :=
  (simpleBruhatUnit a (borelBruhatParameter a b t))⁻¹ * b.val * simpleBruhatUnit a t

/-- The residual right factor remains upper triangular. -/
theorem borelAbsorptionUnit_upper (a : AdjacentPosition n) (b : UpperUnits n K) (t : K) :
    (borelAbsorptionUnit a b t : Matrix (Fin n) (Fin n) K).IsUpperTriangular := by
  let B : Matrix (Fin n) (Fin n) K := b.val.val
  let τ := borelBruhatParameter a b t
  have hB : B.IsUpperTriangular := b.property
  have hbelow : B a.right a.left = 0 := hB a.left_lt_right
  have hτ : τ * B a.right a.right = B a.left a.left * t + B a.left a.right :=
    borelBruhatParameter_mul a b t
  change (((simpleBruhatUnit a τ)⁻¹).val * B *
    simpleBruhatMatrix a t).IsUpperTriangular
  rw [Matrix.coe_units_inv, coe_simpleBruhatUnit, simpleBruhatMatrix_inv, Matrix.mul_assoc]
  intro r c hcr
  change (simpleBruhatInverse a τ * (B * simpleBruhatMatrix a t)) r c = 0
  by_cases hr : r = a.left
  · subst r
    rw [simpleBruhatInverse_mul_left,
      mul_simpleBruhat_other a t B c a.right (ne_of_lt hcr)
        (ne_of_lt (hcr.trans a.left_lt_right))]
    exact hB (hcr.trans a.left_lt_right)
  · by_cases hs : r = a.right
    · subst r
      rw [simpleBruhatInverse_mul_right]
      by_cases hc : c = a.left
      · subst c
        rw [mul_simpleBruhat_left, mul_simpleBruhat_left, hbelow,
          mul_zero, zero_add, hτ]
        ring
      · have hci : c < a.left := by
          have hright := a.right_val
          have hne : c.val ≠ a.left.val := fun h => hc (Fin.ext h)
          change c.val < a.left.val
          change c.val < a.right.val at hcr
          omega
        rw [mul_simpleBruhat_other a t B c a.right hc (ne_of_lt hcr),
          mul_simpleBruhat_other a t B c a.left hc (ne_of_lt hcr),
          hB hcr, hB hci, mul_zero, sub_zero]
    · rw [simpleBruhatInverse_mul_other a τ _ r c hr hs]
      by_cases hc : c = a.left
      · subst c
        have hsr : a.right < r := by
          have hright := a.right_val
          have hne : r.val ≠ a.right.val := fun h => hs (Fin.ext h)
          change a.right.val < r.val
          change a.left.val < r.val at hcr
          omega
        have hrightzero : B r a.right = 0 := hB hsr
        rw [mul_simpleBruhat_left, hB hcr, hrightzero, mul_zero, zero_add]
      · by_cases hd : c = a.right
        · subst c
          rw [mul_simpleBruhat_right, hB (a.left_lt_right.trans hcr), neg_zero]
        · rw [mul_simpleBruhat_other a t B c r hc hd]
          exact hB hcr

/-- The upper invertible residual, ready for the next adjacent factor. -/
def borelAbsorption (a : AdjacentPosition n) (b : UpperUnits n K) (t : K) :
    UpperUnits n K :=
  ⟨borelAbsorptionUnit a b t, borelAbsorptionUnit_upper a b t⟩

/-- Passing the upper factor through the adjacent representative preserves the product. -/
theorem borelAbsorption_identity (a : AdjacentPosition n) (b : UpperUnits n K) (t : K) :
    b.val * simpleBruhatUnit a t =
      simpleBruhatUnit a (borelBruhatParameter a b t) * (borelAbsorption a b t).val := by
  simp only [borelAbsorption, borelAbsorptionUnit, mul_assoc, mul_inv_cancel_left]

/-- The changed affine Bruhat parameter is a bijection of the scalar field. -/
theorem borelBruhatParameter_bijective (a : AdjacentPosition n) (b : UpperUnits n K) :
    Function.Bijective (borelBruhatParameter a b) := by
  constructor
  · intro s t heq
    have hcross := congrArg (fun q => q * b.val.val a.right a.right) heq
    rw [borelBruhatParameter_mul, borelBruhatParameter_mul] at hcross
    exact mul_left_cancel₀ (upperUnits_diag_ne_zero b a.left) (add_right_cancel hcross)
  · intro q
    refine ⟨(b.val.val a.right a.right * q - b.val.val a.left a.right) /
      b.val.val a.left a.left, ?_⟩
    dsimp only [borelBruhatParameter]
    field_simp [upperUnits_diag_ne_zero b a.left, upperUnits_diag_ne_zero b a.right]
    ring

/-- Passing an upper frame through an adjacent representative changes the parameter affinely. -/
theorem borelBruhatParameter_affine (a : AdjacentPosition n) (b : UpperUnits n K) :
    ∃ A C : K, A ≠ 0 ∧ ∀ t, borelBruhatParameter a b t = A * t + C := by
  refine ⟨b.val.val a.left a.left / b.val.val a.right a.right,
    b.val.val a.left a.right / b.val.val a.right a.right,
    div_ne_zero (upperUnits_diag_ne_zero b a.left) (upperUnits_diag_ne_zero b a.right), ?_⟩
  intro t
  simp only [borelBruhatParameter, div_eq_mul_inv]
  ring
end SchubertIntersections
