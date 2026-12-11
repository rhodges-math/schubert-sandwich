import Complexitylib.Encoding.Pairing
import Complexitylib.Classes.P.Unary.Defs

/-! # Certified word families

A polynomial-time check, a rank, a length and a certificate length bound determine a family of
certified words of that length. The word is read as an integer with its first bit least
significant, so that words of a fixed length are distinguished by their values.
-/

namespace StrongHardness

open Complexity

/-- The integer whose binary digits, least significant first, are the bits of the word. -/
def wordValue : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * wordValue w

/-- A word of length `L` has value below `2 ^ L`. -/
theorem wordValue_lt (w : List Bool) : wordValue w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordValue]
  | cons b w ih =>
    simp only [wordValue, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Words of equal length with equal values are equal. -/
theorem wordValue_injective {w w' : List Bool} (hlen : w.length = w'.length)
    (hval : wordValue w = wordValue w') : w = w' := by
  induction w generalizing w' with
  | nil => cases w' <;> simp_all
  | cons b w ih =>
    cases w' with
    | nil => simp at hlen
    | cons b' w' =>
      simp only [wordValue] at hval
      have hb : b = b' := by cases b <;> cases b' <;> simp at hval ⊢ <;> omega
      subst hb
      have hw : wordValue w = wordValue w' := by cases b <;> simp at hval <;> omega
      rw [ih (by simpa using hlen) hw]

/-- The input of a certificate check: the rank and the length in unary, the word, and the
certificate. -/
def certificateTuple (n L : ℕ) (w c : List Bool) : List Bool :=
  pair (List.replicate n true) (pair (List.replicate L true) (pair w c))

/-- A word of length `L` that the check accepts at rank `n` with some certificate whose length is
at most the certificate bound at `n + L`. -/
def CertifiedWord (check : List Bool → Bool) (certLength : Polynomial ℕ) (n L : ℕ)
    (w : List Bool) : Prop :=
  w.length = L ∧ ∃ c : List Bool, c.length ≤ certLength.eval (n + L) ∧
    check (certificateTuple n L w c) = true

end StrongHardness
