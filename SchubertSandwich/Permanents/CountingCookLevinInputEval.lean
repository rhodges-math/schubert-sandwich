import SchubertSandwich.Permanents.CountingCookLevinInput

/-!
# Semantics of free witness start clauses

The modified start clauses retain the initial state and heads. Each free input position permits
exactly the two Boolean symbols; every other position is fixed to the corresponding template symbol.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- The witness-cell clause permits Boolean symbols, and every fixed-cell clause is its unit. -/
theorem freeInputClauseF_eval (assignment : Assignment) (states steps positions : ℕ)
    (fixedPrefix : List Bool) (width tape position : ℕ) :
    Clause.eval assignment
      (freeInputClauseF states steps positions fixedPrefix width tape position) =
        true ↔
      if witnessInputPosition fixedPrefix.length width tape position then
        assignment.get (vCellF states steps positions 0 tape position (symIdx Γ.zero)) = true ∨
          assignment.get (vCellF states steps positions 0 tape position (symIdx Γ.one)) = true
      else assignment.get (vCellF states steps positions 0 tape position
        (symIdx (initCellSym (fixedPrefix ++ List.replicate width false) tape position))) =
          true := by
  unfold freeInputClauseF
  split <;> simp [Clause.eval, Lit.eval]

/-- The flat cell family enforces one symbol at each bounded time, tape and position. -/
theorem oneHotCellsF_eval (states steps positions : ℕ) (assignment : Assignment) :
    CNF.eval assignment (oneHotCellsF states steps positions) = true ↔
      ∀ time ≤ steps, ∀ tape < 3, ∀ position ≤ positions,
        CNF.eval assignment (exactlyOne ((List.range 4).map
          (vCellF states steps positions time tape position))) = true := by
  simp only [oneHotCellsF, cnf_eval_flatMap, List.all_eq_true, List.mem_range, Nat.lt_succ_iff]

/-- Evaluation of the free start family gives exactly its state, head and cell conditions. -/
theorem freeStartClausesF_eval (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool)
    (width : ℕ) (assignment : Assignment) :
    let positions := steps + (fixedPrefix ++ List.replicate width false).length + 1
    let states := Fintype.card N.Q
    CNF.eval assignment (freeStartClausesF N steps fixedPrefix width) = true ↔
      assignment.get (vStateF states steps positions 0 (stateIdx N N.qstart)) = true ∧
      (∀ tape < 3, assignment.get (vHeadF states steps positions 0 tape 0) = true) ∧
      ∀ tape < 3, ∀ position ≤ positions,
        Clause.eval assignment (freeInputClauseF states steps positions fixedPrefix
          width tape position) = true := by
  simp [freeStartClausesF, CNF.eval, unit_eval, List.all_flatMap, List.all_eq_true]

/-- Evaluation of the original flat start family gives its exact fixed initial configuration. -/
theorem startClausesF_eval (N : NTM 1) (steps : ℕ) (input : List Bool) (assignment : Assignment) :
    let positions := steps + input.length + 1
    let states := Fintype.card N.Q
    CNF.eval assignment (startClausesF N steps input) = true ↔
      assignment.get (vStateF states steps positions 0 (stateIdx N N.qstart)) = true ∧
      (∀ tape < 3, assignment.get (vHeadF states steps positions 0 tape 0) = true) ∧
      ∀ tape < 3, ∀ position ≤ positions, assignment.get (vCellF states steps positions
        0 tape position (symIdx (initCellSym input tape position))) = true := by
  simp [startClausesF, CNF.eval, unit_eval, List.all_flatMap, List.all_eq_true]

/-- The original flat tableau is satisfied exactly when all seven emitted families are. -/
theorem tableauCNFFlat_eval_split (N : NTM 1) (steps : ℕ) (input : List Bool)
    (assignment : Assignment) :
    let positions := steps + input.length + 1
    let states := Fintype.card N.Q
    CNF.eval assignment (tableauCNFFlat N steps input) = true ↔
      CNF.eval assignment (oneHotStatesF N steps positions) = true ∧
      CNF.eval assignment (oneHotCellsF states steps positions) = true ∧
      CNF.eval assignment (oneHotHeadsF states steps positions) = true ∧
      CNF.eval assignment (startClausesF N steps input) = true ∧
      CNF.eval assignment (frameClausesF states steps positions) = true ∧
      CNF.eval assignment (activeTransitionClausesF N steps positions) = true ∧
      CNF.eval assignment (acceptClausesF N steps positions) = true := by
  simp only [tableauCNFFlat, CNF.eval_append, Bool.and_eq_true, and_assoc]

/-- The free-witness tableau is satisfied exactly when its seven families and padding are. -/
theorem freeTableauCNF_eval_split (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool)
    (width : ℕ) (assignment : Assignment) :
    let positions := steps + (fixedPrefix ++ List.replicate width false).length + 1
    let states := Fintype.card N.Q
    CNF.eval assignment (freeTableauCNF N steps fixedPrefix width) = true ↔
      CNF.eval assignment (oneHotStatesF N steps positions) = true ∧
      CNF.eval assignment (oneHotCellsF states steps positions) = true ∧
      CNF.eval assignment (oneHotHeadsF states steps positions) = true ∧
      CNF.eval assignment (freeStartClausesF N steps fixedPrefix width) = true ∧
      CNF.eval assignment (frameClausesF states steps positions) = true ∧
      CNF.eval assignment (activeTransitionClausesF N steps positions) = true ∧
      CNF.eval assignment (acceptClausesF N steps positions) = true ∧
      CNF.eval assignment (cookLevinPaddingCNF states steps positions) = true := by
  simp only [freeTableauCNF, CNF.eval_append, Bool.and_eq_true, and_assoc]

end Permanents
