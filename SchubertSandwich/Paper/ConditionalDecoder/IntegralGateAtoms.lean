import SchubertSandwich.Paper.ConditionalTargetLiftGates
import Mathlib.Data.Rat.Cast.CharZero

/-! # Integer equations for rationals already present in a gate program -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets MvPolynomial

/-- Only a literal gate needs a nontrivial coefficient denominator. -/
def TargetRationalProgram.literalDenominator {ι : Type*} (p : TargetRationalProgram ι)
    (literals : Fin p.size → ℚ) (i : Fin p.size) : ℕ :=
  match p.gate i with | .constant _ => (literals i).den | _ => 1

/-- The cleared gate equations have positive scaling factors. -/
theorem TargetRationalProgram.literalDenominator_pos {ι : Type*} (p : TargetRationalProgram ι)
    (literals : Fin p.size → ℚ) (i : Fin p.size) : 0 < p.literalDenominator literals i := by
  unfold TargetRationalProgram.literalDenominator
  split
  · exact (literals i).den_pos
  all_goals exact Nat.zero_lt_one

/-- The integral gate equation writes the literal as its numerator over denominator. -/
def TargetRationalProgram.integralEquation {ι ρ : Type*} (p : TargetRationalProgram ι)
    (literals : Fin p.size → ℚ) (input : ι → ρ) (i : Fin p.size) :
    MvPolynomial (ρ ⊕ Fin p.size) ℤ :=
  let read := X ∘ p.wire input i
  let out := X (Sum.inr i)
  match p.gate i with
  | .constant _ => C ((literals i).den : ℤ) * out - C (literals i).num
  | .add a b => out - (read a + read b)
  | .sub a b => out - (read a - read b)
  | .mul a b => out - read a * read b
  | .div a b => out * read b - read a

/-- The integer gate equation is its original equation times a positive literal denominator. -/
theorem TargetRationalProgram.integralEquation_spec {ι ρ : Type*} (p : TargetRationalProgram ι)
    (literals : Fin p.size → ℚ) (h : ∀ i r, p.gate i = .constant r → r = literals i)
    (input : ι → ρ) (i : Fin p.size) :
    map (Int.castRingHom ℝ) (p.integralEquation literals input i) =
      C (p.literalDenominator literals i : ℝ) * p.equation input i := by
  cases hg : p.gate i with
  | constant r =>
    have he : ((literals i).num : ℝ) = ((literals i).den : ℝ) * r := by
      rw [h i r hg, Rat.cast_def, mul_comm ((literals i).den : ℝ), div_mul_cancel₀]
      exact_mod_cast (literals i).den_nz
    simp only [TargetRationalProgram.integralEquation, TargetRationalProgram.equation,
      TargetRationalProgram.literalDenominator, hg, map_sub, map_mul, map_C, map_X,
      Int.coe_castRingHom, Int.cast_natCast, he, mul_sub]
  | add a b =>
    simp only [TargetRationalProgram.integralEquation, TargetRationalProgram.equation,
      TargetRationalProgram.literalDenominator, hg, map_sub, map_add, map_X, Function.comp_apply,
      Nat.cast_one, C_1, one_mul]
  | sub a b =>
    simp only [TargetRationalProgram.integralEquation, TargetRationalProgram.equation,
      TargetRationalProgram.literalDenominator, hg, map_sub, map_X, Function.comp_apply,
      Nat.cast_one, C_1, one_mul]
  | mul a b | div a b =>
    simp only [TargetRationalProgram.integralEquation, TargetRationalProgram.equation,
      TargetRationalProgram.literalDenominator, hg, map_sub, map_mul, map_X, Function.comp_apply,
      Nat.cast_one, C_1, one_mul]

end Sandwich
