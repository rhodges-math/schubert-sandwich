import SchubertSandwich.LinearProgramming.Words.Basic

/-!
# Rational values encoded by two signed words

A rational output consists of fixed-width signed numerator and denominator words. Decoding
recovers their quotient when the two integers fit their widths. Concatenating two polynomial-time
word computations yields a polynomial-time rational output.
-/

namespace Encodings

open Complexity LinearProgramming

/-- A numerator and denominator written as two signed words of the same width. -/
def rationalWords (W : ℕ) (num den : ℤ) : List Bool := word W num ++ word W den

/-- The rational quotient decoded from two signed words of width `W`. -/
def rationalWordValue (W : ℕ) (bits : List Bool) : ℚ :=
  (wordInt (bits.take W) : ℚ) / (wordInt (bits.drop W) : ℚ)

/-- The initial word of a rational pair encoding is its numerator word. -/
theorem take_rationalWords (W : ℕ) (num den : ℤ) :
    (rationalWords W num den).take W = word W num := by
  have ht : (word W num).take W = word W num :=
    List.take_of_length_le (by rw [length_word])
  rw [rationalWords, List.take_append, ht, length_word, Nat.sub_self, List.take_zero,
    List.append_nil]

/-- Removing the initial word of a rational pair encoding leaves its denominator word. -/
theorem drop_rationalWords (W : ℕ) (num den : ℤ) :
    (rationalWords W num den).drop W = word W den := by
  have hd : (word W num).drop W = [] := List.drop_eq_nil_of_le (by rw [length_word])
  rw [rationalWords, List.drop_append, hd, length_word, Nat.sub_self, List.drop_zero,
    List.nil_append]

/-- Decoding a pair of integers that fit their signed words recovers their rational quotient. -/
theorem rationalWords_value {W : ℕ} {num den : ℤ} (hnum : Fits W num) (hden : Fits W den) :
    rationalWordValue W (rationalWords W num den) = (num : ℚ) / den := by
  rw [rationalWordValue, take_rationalWords, drop_rationalWords,
    wordInt_word hnum, wordInt_word hden]

/-- Concatenating polynomial-time numerator and denominator words is polynomial-time. -/
theorem rationalWords_mem_FP {W : List Bool → ℕ} {num den : List Bool → ℤ}
    (hnum : WordFn W num) (hden : WordFn W den) :
    (fun z => rationalWords (W z) (num z) (den z)) ∈ FP :=
  Cobham.appendFn_mem_FP hnum hden

end Encodings
