import SchubertSandwich.Encodings.WordWidths
import SchubertSandwich.LinearProgramming.Matrix.InverseWords

/-! # Determinant parity from fraction-free elimination

The regularity test handles zero determinants. For a nonsingular integer matrix the
certified denominator is the square of its determinant, which has the same parity.
-/

namespace Encodings

open Complexity LinearProgramming

private theorem wordOneBit_iff (a : ℤ) :
    ((word 1 a)[0]?).getD false = true ↔ a % 2 = 1 := by
  obtain ⟨bit, hbit⟩ := List.length_eq_one_iff.mp (length_word 1 a)
  have hval := binValLE_word 1 a
  rw [hbit, residue] at hval
  have hm : 0 ≤ a % 2 := Int.emod_nonneg _ (by decide)
  rw [hbit]
  cases bit
  · change 0 = (a % (2 : ℤ) ^ 1).toNat at hval
    norm_num only [pow_one] at hval
    simp only [List.getElem?_cons_zero, Option.getD_some, Bool.false_eq_true, false_iff]
    omega
  · change 1 = (a % (2 : ℤ) ^ 1).toNat at hval
    norm_num only [pow_one] at hval
    simp only [List.getElem?_cons_zero, Option.getD_some, true_iff]
    omega

private theorem integerSquare_mod_two (a : ℤ) : a ^ 2 % 2 = a % 2 := by
  rw [pow_two, Int.mul_emod]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> decide

/-- With a certified binary bound, the parity of a square integer determinant is in P. -/
theorem determinantOdd_fpPred {W N U : List Bool → ℕ} {B : List Bool → ℕ → ℕ → ℤ}
    {X : List Bool → List Bool}
    (hW : UnaryFn W) (hN : UnaryFn N) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (N z) (N z))
    (hB : ∀ z a, a < N z → ∀ b, b < N z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hwidth : ∀ z, inverseWordWidth (N z) (U z) 0 ≤ W z) :
    FPPred (fun z => (Matrix.of fun a b : Fin (N z) => B z a b).det % 2 = 1) := by
  have hw (z : List Bool) : 1 ≤ W z := by
    have h := hwidth z
    unfold inverseWordWidth at h
    omega
  have hregular := inverseNonsingular_fpPred hW hN hX hrep hB hwidth
  have hden := safeInverseDen_wordFn hW hN hX hrep hB hwidth
  have hlow := hden.narrow (UnaryFn.const 1) hw
  apply (hregular.and (FPPred.getBit hlow.mem_FP (UnaryFn.const 0))).of_iff
  intro z
  rw [wordOneBit_iff]
  by_cases h : (Matrix.of fun a b : Fin (N z) => B z a b).det = 0
  · simp [h]
  · rw [safeInverseDen_of_regular _ _ h, inverseDen_eq_det_sq, integerSquare_mod_two]
    exact and_iff_right h

end Encodings
