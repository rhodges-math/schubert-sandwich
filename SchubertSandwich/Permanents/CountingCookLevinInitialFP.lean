import SchubertSandwich.Permanents.CountingCookLevinEmit

/-!
# Effective initial tape symbols and free-cell clauses

The template's initial symbol is determined by the tape, position and one input bit. The witness
mask selects the binary disjunction; every remaining cell keeps its original initial-symbol unit.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- Initial symbols have a direct bounded input-read formula for their four symbol indices. -/
theorem symIdx_initCellSym (input : List Bool) (tape position : ℕ) :
    symIdx (initCellSym input tape position) =
      if position = 0 then 3 else
        if tape = 0 ∧ position ≤ input.length then
          if input[position - 1]?.getD false then 1 else 0
        else 2 := by
  by_cases hposition : position = 0
  · simp [initCellSym, hposition, symIdx]
  · by_cases htape : tape = 0
    · subst tape
      by_cases hbound : position ≤ input.length
      · have hindex : position - 1 < input.length := by omega
        rw [initCellSym, ite_eq_right hposition, ite_eq_left rfl]
        simp only [true_and, ite_eq_right hposition, ite_eq_left hbound, List.getElem?_map,
          List.getElem?_eq_getElem hindex, Option.map_some, Option.getD_some]
        cases input[position - 1] <;> rfl
      · have hindex : input.length ≤ position - 1 := by omega
        simp [initCellSym, hposition, hbound, List.getElem?_eq_none hindex, symIdx]
    · simp [initCellSym, hposition, htape, symIdx]

/-- The symbol index of an initial cell is polynomial-time in unary. -/
theorem initCellSym_index_unary {input : List Bool → List Bool} {tape position : List Bool → ℕ}
    (hinput : input ∈ FP) (htape : UnaryFn tape) (hposition : UnaryFn position) :
    UnaryFn fun z => symIdx (initCellSym (input z) (tape z) (position z)) := by
  have hbit := FPPred.getBit hinput (hposition.sub (UnaryFn.const 1))
  have hinside := (FPPred.eq htape (UnaryFn.const 0)).and
    (FPPred.le hposition (UnaryFn.length hinput))
  have hcode := UnaryFn.ite (FPPred.eq hposition (UnaryFn.const 0)) (UnaryFn.const 3)
    (UnaryFn.ite hinside (UnaryFn.ite hbit (UnaryFn.const 1) (UnaryFn.const 0)) (UnaryFn.const 2))
  refine hcode.of_eq fun z => ?_
  rw [symIdx_initCellSym]

/-- The free input-cell mask is a polynomial-time predicate on its unary arguments. -/
theorem witnessInputPosition_fpPred {prefixLength width tape position : List Bool → ℕ}
    (hprefix : UnaryFn prefixLength) (hwidth : UnaryFn width) (htape : UnaryFn tape)
    (hposition : UnaryFn position) :
    FPPred fun z => witnessInputPosition (prefixLength z) (width z) (tape z) (position z) :=
  ((FPPred.eq htape (UnaryFn.const 0)).and
    ((FPPred.lt hprefix hposition).and (FPPred.le hposition (hprefix.add hwidth))))

/-- One free-cell or fixed-cell start clause is encoded in polynomial time. -/
theorem freeInputClauseF_encode_mem_FP {states steps positions width tape position : List Bool → ℕ}
    {fixedPrefix : List Bool → List Bool} (hstates : UnaryFn states) (hsteps : UnaryFn steps)
    (hpositions : UnaryFn positions) (hprefix : fixedPrefix ∈ FP) (hwidth : UnaryFn width)
    (htape : UnaryFn tape) (hposition : UnaryFn position) :
    (fun z => CNF.encode [freeInputClauseF (states z) (steps z) (positions z)
      (fixedPrefix z) (width z) (tape z) (position z)]) ∈ FP := by
  have hmask := witnessInputPosition_fpPred (UnaryFn.length hprefix) hwidth htape hposition
  have hzero := vCellF_unary hstates hsteps hpositions (UnaryFn.const 0) htape hposition
    (UnaryFn.const 0)
  have hone := vCellF_unary hstates hsteps hpositions (UnaryFn.const 0) htape hposition
    (UnaryFn.const 1)
  have htemplate := Cobham.appendFn_mem_FP hprefix (hwidth.replicate_mem_FP false)
  have hsymbol := initCellSym_index_unary htemplate htape hposition
  have hfixed := vCellF_unary hstates hsteps hpositions (UnaryFn.const 0) htape hposition hsymbol
  refine mem_FP_of_eq (hmask.ite_mem_FP (binaryClause_encode_mem_FP hzero hone)
    (unitClause_encode_mem_FP true hfixed)) fun z => ?_
  unfold freeInputClauseF
  split <;> rfl

end Permanents
