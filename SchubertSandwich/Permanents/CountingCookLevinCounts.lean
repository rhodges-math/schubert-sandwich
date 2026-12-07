import SchubertSandwich.Permanents.CountingCookLevinInput
import SchubertSandwich.Permanents.CountingCookLevinParameters
import Mathlib.Data.Nat.Choose.Basic

/-!
# Clause counts before and inside the initial family

Each exactly-one family contributes one positive clause and one clause for each pair. The three
one-hot families and the initial configuration thus have explicit effective clause counts.
-/

noncomputable section

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- Pairwise exclusion contributes one clause for each unordered pair of list positions. -/
theorem atMostOne_length (indices : List ℕ) :
    (atMostOne indices).length = indices.length.choose 2 := by
  induction indices with
  | nil => rfl
  | cons index indices ih =>
      simp only [atMostOne, List.length_append, List.length_map, ih, List.length_cons,
        Nat.choose_succ_succ, Nat.choose_one_right]

/-- Exactly-one contributes its positive clause and all pairwise exclusion clauses. -/
theorem exactlyOne_length (indices : List ℕ) :
    (exactlyOne indices).length = 1 + indices.length.choose 2 := by
  simp only [exactlyOne, List.length_cons, atMostOne_length]
  omega

/-- The number of clauses in the three one-hot families preceding the initial configuration. -/
def oneHotClauseCount (states steps positions : ℕ) : ℕ :=
  (steps + 1) * (1 + states.choose 2) + (steps + 1) * 3 * (positions + 1) * 7 +
    (steps + 1) * 3 * (1 + (positions + 1).choose 2)

/-- The exact length of the original one-hot prefix is its explicit natural count. -/
theorem oneHotClauseCount_eq (N : NTM 1) (steps positions : ℕ) :
    (oneHotStatesF N steps positions ++ oneHotCellsF (Fintype.card N.Q) steps positions ++
      oneHotHeadsF (Fintype.card N.Q) steps positions).length =
      oneHotClauseCount (Fintype.card N.Q) steps positions := by
  have hfour : Nat.choose 4 2 = 6 := by decide
  simp [oneHotStatesF, oneHotCellsF, oneHotHeadsF, List.length_flatMap,
    exactlyOne_length, oneHotClauseCount, hfour]
  ring

/-- The initial state, three heads and all three tape-cell families give this clause count. -/
def startClauseCount (positions : ℕ) : ℕ := 4 + 3 * (positions + 1)

/-- The original start family has the declared explicit clause count. -/
theorem startClauseCount_eq (N : NTM 1) (steps : ℕ) (input : List Bool) :
    (startClausesF N steps input).length = startClauseCount (steps + input.length + 1) := by
  simp [startClausesF, List.length_flatMap, startClauseCount]
  omega

/-- A unary effective natural has an effective unordered-pair count. -/
theorem chooseTwo_unary {value : List Bool → ℕ} (hvalue : UnaryFn value) :
    UnaryFn fun z => (value z).choose 2 :=
  ((hvalue.mul (hvalue.sub (UnaryFn.const 1))).div (UnaryFn.const 2)).of_eq
    fun z => (Nat.choose_two_right (value z)).symm

/-- The clause count of the one-hot prefix is polynomial-time in unary. -/
theorem oneHotClauseCount_unary {states steps positions : List Bool → ℕ}
    (hstates : UnaryFn states) (hsteps : UnaryFn steps) (hpositions : UnaryFn positions) :
    UnaryFn fun z => oneHotClauseCount (states z) (steps z) (positions z) :=
  (((hsteps.add (UnaryFn.const 1)).mul ((UnaryFn.const 1).add (chooseTwo_unary hstates))).add
    ((((hsteps.add (UnaryFn.const 1)).mul (UnaryFn.const 3)).mul
      (hpositions.add (UnaryFn.const 1))).mul (UnaryFn.const 7))).add
        (((hsteps.add (UnaryFn.const 1)).mul (UnaryFn.const 3)).mul
          ((UnaryFn.const 1).add (chooseTwo_unary (hpositions.add (UnaryFn.const 1)))))

/-- The initial-family clause count is polynomial-time in unary. -/
theorem startClauseCount_unary {positions : List Bool → ℕ} (hpositions : UnaryFn positions) :
    UnaryFn fun z => startClauseCount (positions z) :=
  (UnaryFn.const 4).add ((UnaryFn.const 3).mul (hpositions.add (UnaryFn.const 1)))

end Permanents
