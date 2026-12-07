import SchubertSandwich.Permanents.CountingCookLevinSplice
import SchubertSandwich.Permanents.CountingCookLevinCounts
import SchubertSandwich.Permanents.CountingCookLevinStartFP
import SchubertSandwich.Permanents.CountingCookLevinPaddingFP
import Complexitylib.SAT.CookLevin.Assembly

/-!
# The uniform parsimonious tableau emitter

The original polynomial-time Cook-Levin emitter supplies every computation clause. Replacing its
initial family and appending canonical padding gives the exact free-witness formula in FP.
-/

noncomputable section

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- The encoded free-witness tableau at its fixed polynomial verification budget. -/
def freeTableauCode (N : NTM 1) (budget : Polynomial ℕ)
    (fixedPrefix : List Bool) (width : ℕ) : List Bool :=
  CNF.encode (freeTableauCNF N (cookLevinSteps budget fixedPrefix width) fixedPrefix width)

/-- The free formula is exactly a start-family splice of the original emitter plus padding. -/
theorem freeTableauCode_eq_splice (N : NTM 1) (budget : Polynomial ℕ)
    (fixedPrefix : List Bool) (width : ℕ) :
    freeTableauCode N budget fixedPrefix width =
      replaceClauseBlock
        (reductionFn N budget.eval (fixedPrefix ++ List.replicate width false))
        (oneHotClauseCount (Fintype.card N.Q) (cookLevinSteps budget fixedPrefix width)
          (cookLevinPositions budget fixedPrefix width))
        (startClauseCount (cookLevinPositions budget fixedPrefix width))
        (CNF.encode (freeStartClausesF N (cookLevinSteps budget fixedPrefix width)
          fixedPrefix width)) ++
      CNF.encode (cookLevinPaddingCNF (Fintype.card N.Q)
        (cookLevinSteps budget fixedPrefix width)
        (cookLevinPositions budget fixedPrefix width)) := by
  let steps := cookLevinSteps budget fixedPrefix width
  let positions := cookLevinPositions budget fixedPrefix width
  have hsplice := replaceClauseBlock_encode
    (oneHotStatesF N steps positions ++ oneHotCellsF (Fintype.card N.Q) steps positions ++
      oneHotHeadsF (Fintype.card N.Q) steps positions)
    (startClausesF N steps (fixedPrefix ++ List.replicate width false))
    (frameClausesF (Fintype.card N.Q) steps positions ++
      activeTransitionClausesF N steps positions ++ acceptClausesF N steps positions)
    (CNF.encode (freeStartClausesF N steps fixedPrefix width))
  rw [oneHotClauseCount_eq, startClauseCount_eq] at hsplice
  have h := congrArg (fun bits => bits ++ CNF.encode
    (cookLevinPaddingCNF (Fintype.card N.Q) steps positions)) hsplice.symm
  simpa only [freeTableauCode, reductionFn, freeTableauCNF, tableauCNFFlat, CNF.encode_append,
    List.append_assoc, steps, positions, cookLevinSteps, cookLevinPositions] using h

/-- Effective prefixes and witness widths give a closed FP emitter for the parsimonious formula. -/
theorem freeTableauCode_mem_FP (N : NTM 1) (budget : Polynomial ℕ)
    {fixedPrefix : List Bool → List Bool} {width : List Bool → ℕ}
    (hprefix : fixedPrefix ∈ FP) (hwidth : UnaryFn width) :
    (fun z => freeTableauCode N budget (fixedPrefix z) (width z)) ∈ FP := by
  have hsteps := cookLevinSteps_unary budget hprefix hwidth
  have hpositions := cookLevinPositions_unary budget hprefix hwidth
  have htemplate := Cobham.appendFn_mem_FP hprefix (hwidth.replicate_mem_FP false)
  have hcore := mem_FP_comp htemplate (reductionFn_mem_FP N budget)
  have hbefore := oneHotClauseCount_unary (UnaryFn.const (Fintype.card N.Q)) hsteps hpositions
  have hstart := freeStartClausesF_encode_mem_FP N hsteps hprefix hwidth
  have hsplice := replaceClauseBlock_mem_FP hcore hstart hbefore
    (startClauseCount_unary hpositions)
  have hpadding := cookLevinPadding_encode_mem_FP (UnaryFn.const (Fintype.card N.Q))
    hsteps hpositions
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP hsplice hpadding) fun z =>
    (freeTableauCode_eq_splice N budget (fixedPrefix z) (width z)).symm

end Permanents
