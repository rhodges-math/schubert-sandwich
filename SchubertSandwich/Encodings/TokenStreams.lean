import SchubertSandwich.Encodings.PositiveIntegers

/-!
# Streams of self-delimiting integer tokens

Concatenating positive-integer tokens gives an unambiguous stream. Repeatedly dropping the
declared first token is polynomial-time for a unary number of steps and never enlarges the state.
-/

namespace Encodings

open Complexity

/-- Concatenate the self-delimiting codes of the entries of an integer list. -/
def positiveListCode (values : List ℕ) : List Bool := values.flatMap positiveIntCode

/-- The unconsumed stream after dropping a specified number of declared tokens. -/
def tokenTail (code : List Bool) (count : ℕ) : List Bool :=
  positiveRemainder^[count] code


/-- Each further token advances the same total stream parser once. -/
theorem tokenTail_succ (code : List Bool) (count : ℕ) :
    tokenTail code (count + 1) = positiveRemainder (tokenTail code count) :=
  Function.iterate_succ_apply' positiveRemainder count code

/-- Dropping a prefix of encoded integer tokens preserves precisely the unconsumed suffix. -/
theorem tokenTail_positiveListCode (values : List ℕ) (tail : List Bool) (count : ℕ)
    (hcount : count ≤ values.length) :
    tokenTail (positiveListCode values ++ tail) count =
      positiveListCode (values.drop count) ++ tail := by
  induction values generalizing count with
  | nil =>
      have hzero : count = 0 := by simpa using hcount
      subst count
      rfl
  | cons value values ih =>
      cases count with
      | zero => rfl
      | succ count =>
          have htail : count ≤ values.length := by simpa using hcount
          simpa only [positiveListCode, List.flatMap_cons, List.append_assoc, tokenTail,
            Function.iterate_succ_apply, positiveRemainder_code_append,
            List.drop_succ_cons] using ih count htail


/-- Every encoded token contributes at least one bit, including the total zero convention. -/
theorem length_le_positiveListCode_length (values : List ℕ) :
    values.length ≤ (positiveListCode values).length := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      simp only [positiveListCode, List.flatMap_cons, List.length_append,
        length_positiveIntCode, List.length_cons] at ih ⊢
      omega


/-- A polynomially bounded number of total token-parser steps is polynomial-time. -/
theorem tokenTail_mem_FP {code : List Bool → List Bool} {count : List Bool → ℕ}
    (hcode : code ∈ FP) (hcount : UnaryFn count) :
    (fun z => tokenTail (code z) (count z)) ∈ FP := by
  have hstep : positiveRemainder ∈ FP := positiveRemainder_mem_FP id_mem_FP
  have hloop := iterate_mem_FP_of_step_le hstep hcode hcount.mem_FP 0 (by
    intro z index _
    rw [Function.iterate_succ_apply']
    exact (positiveRemainder_length_le _).trans_eq (Nat.add_zero _).symm)
  exact mem_FP_of_eq hloop (fun z => by simp only [List.length_replicate, tokenTail])

end Encodings
