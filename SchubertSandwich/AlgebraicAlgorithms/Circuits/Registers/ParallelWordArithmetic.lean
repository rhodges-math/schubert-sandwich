import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ModularWord
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelAdder
import SchubertSandwich.LinearProgramming.Words.Mul

/-! # Parallel fixed-width addition and shifted partial products -/

namespace RelativizedClasses

open Complexity LinearProgramming

/-- Carry lookahead implements addition in the fixed-width word ring. -/
theorem lookaheadAdd_modularWord (W : ℕ) (x y : ZMod (2 ^ W)) :
    (lookaheadAdd false (modularWord W x) (modularWord W y)).2 = modularWord W (x + y) := by
  have hlen : (modularWord W x).length = (modularWord W y).length := by simp [modularWord]
  rw [lookaheadAdd_eq_addBitsLE _ _ _ hlen, ← addBits_eq _ _ hlen.symm]
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  change wadd (modularWord W (a : ZMod (2 ^ W))) (modularWord W (b : ZMod (2 ^ W))) = _
  rw [← Int.cast_add, modularWord_intCast, modularWord_intCast, modularWord_intCast, wadd_word]

/-- The shifted partial products in their increasing source bit order. The multiplicative
notation is used for the additive monoid of the word ring. -/
def shiftedProductTerms {W : ℕ} (x : ZMod (2 ^ W)) :
    ℕ → List Bool → List (Multiplicative (ZMod (2 ^ W)))
  | _, [] => []
  | i, b :: bits => Multiplicative.ofAdd (if b then x * 2 ^ i else 0) ::
      shiftedProductTerms x (i + 1) bits

/-- Each multiplier bit contributes one addend to the partial product. -/
@[simp]
private theorem shiftedProductTerms_length {W : ℕ} (x : ZMod (2 ^ W)) (i : ℕ) (bits : List Bool) :
    (shiftedProductTerms x i bits).length = bits.length := by
  induction bits generalizing i with
  | nil => rfl
  | cons b bits ih => simp [shiftedProductTerms, ih]

/-- The partial products sum to the shifted product in the modular ring. -/
theorem shiftedProductTerms_prod {W : ℕ} (x : ZMod (2 ^ W)) (i : ℕ) (bits : List Bool) :
    (shiftedProductTerms x i bits).prod.toAdd = x * 2 ^ i * (binValLE bits : ZMod (2 ^ W)) := by
  induction bits generalizing i with
  | nil => simp [shiftedProductTerms, binValLE]
  | cons b bits ih =>
    simp only [shiftedProductTerms, List.prod_cons, toAdd_mul,
      toAdd_ofAdd, ih, binValLE_cons, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, pow_succ]
    cases b <;> simp <;> ring

end RelativizedClasses
