import SchubertSandwich.Paper.GridOffsets
import SchubertSandwich.LinearProgramming.Words.Quotient

/-! # Polynomial-time clipped grid division

A clipped rational ceiling is computed using one signed-word quotient. The before-division
numerator is formed by clamping at zero and adding the positive denominator minus one.
-/

namespace Sandwich

open Complexity LinearProgramming

/-- The clipped ceiling quotient of a signed numerator and an integer denominator. -/
def gridCeilQuotient (a b : ℤ) : ℤ := (max a 0 + b - 1).tdiv b

/-- With a positive denominator the word quotient is the clipped rational ceiling. -/
theorem gridCeilQuotient_eq {a : ℤ} {b : ℕ} (hb : 0 < b) :
    gridCeilQuotient a b = (⌈(a : ℚ) / (b : ℚ)⌉₊ : ℤ) := by
  have h : max a 0 + (b : ℤ) - 1 = ((a.toNat + b - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ a.toNat + b), Nat.cast_add, Nat.cast_one,
      Int.toNat_eq_max]
  rw [gridCeilQuotient, h, ← Int.ofNat_tdiv, natCeil_int_div hb]

/-- The clipped quotient uses polynomial time at a width fitting both division operands. -/
theorem gridCeilQuotient_wordFn {W : List Bool → ℕ} {a b : List Bool → ℤ}
    (ha : WordFn W a) (hb : WordFn W b) (hfit : ∀ x, Fits (W x) (a x))
    (hden : ∀ x, Fits (W x) (b x)) (hwidth : ∀ x, 2 ≤ W x)
    (hnum : ∀ x, Fits (W x) (max (a x) 0 + b x - 1)) :
    WordFn W fun x => gridCeilQuotient (a x) (b x) := by
  have hzero := WordFn.const ha.width 0
  have hclipped : WordFn W (fun x => max (a x) 0) := by
    refine (WordFn.ite (FPPred.neg_of_wordFn ha hfit) hzero ha).of_eq fun x => ?_
    by_cases h : a x < 0
    · rw [ite_eq_left h, max_eq_right h.le]
    · rw [ite_eq_right h, max_eq_left (le_of_not_gt h)]
  exact ((hclipped.add hb).sub (WordFn.const ha.width 1)).tdiv_total hb hnum hden hwidth

end Sandwich
