import SchubertSandwich.LinearProgramming.Vectors.Loop

/-! # Changing signed word widths

Taking a prefix reduces the encoded residue modulo the smaller power of two.
-/

namespace LinearProgramming

open Complexity

/-- A shorter prefix is the word of the same integer at the smaller width. -/
theorem take_word {V W : ℕ} (hV : V ≤ W) (a : ℤ) : (word W a).take V = word V a := by
  apply eq_word_iff.mpr
  refine ⟨by rw [List.length_take, length_word, min_eq_left hV], ?_⟩
  rw [binValLE_take, binValLE_word]
  push_cast
  rw [residue_cast]
  exact (Int.mod_modEq _ _).trans (Int.ModEq.of_dvd (pow_dvd_pow 2 hV) (Int.mod_modEq a _))

/-- Narrowing each output of a word program preserves polynomial time. -/
theorem WordFn.narrow {V W : List Bool → ℕ} {a : List Bool → ℤ} (ha : WordFn W a)
    (hV : UnaryFn V) (hle : ∀ z, V z ≤ W z) : WordFn V a :=
  mem_FP_of_eq (take_mem_FP ha.mem_FP hV) fun z => take_word (hle z) (a z)

/-- A fitting signed word can be extended to any larger polynomial-time width. -/
theorem WordFn.widen {V W : List Bool → ℕ} {a : List Bool → ℤ} (ha : WordFn V a)
    (hW : UnaryFn W) (hle : ∀ z, V z ≤ W z) (hfit : ∀ z, Fits (V z) (a z)) :
    WordFn W a := by
  have hu : WordFn W (fun z => (binValLE (word (V z) (a z)) : ℤ)) :=
    mem_FP_of_eq (fitTo_mem_FP hW ha.mem_FP) fun z => fitTo_unsigned_word _ _ (by
      rw [length_word]
      exact hle z)
  have hp := (WordFn.const hW 2).pow ha.width
  refine (WordFn.ite (FPPred.neg_of_wordFn ha hfit) (hu.sub hp) hu).of_eq fun z => ?_
  calc
    _ = wordInt (word (V z) (a z)) := by simp [wordInt, msb_word (hfit z)]
    _ = a z := wordInt_word (hfit z)

end LinearProgramming
