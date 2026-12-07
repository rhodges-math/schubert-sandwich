import SchubertSandwich.Permanents.CountingCookLevinUniqueness

/-!
# Uniqueness of tableau cells and heads

Representation supplies a common true symbol and head position on each tape. Exactly-one clauses
then determine all cell and head bits, so equal initial words and choices determine every used slot.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- Representation gives the selected cell symbol on each of the three tapes. -/
theorem represents_cell_get {N : NTM 1} {assignment : Assignment} {positions time : ℕ}
    {configuration : Cfg 1 N.Q} (h : Represents N assignment positions time configuration)
    {tape position : ℕ} (htape : tape < 3) (hposition : position ≤ positions) :
    assignment.get (vCell time tape position (symIdx
      (if tape = 0 then configuration.input.cells position
        else if tape = 1 then (configuration.work 0).cells position
        else configuration.output.cells position))) = true := by
  have ht : tape = 0 ∨ tape = 1 ∨ tape = 2 := by omega
  rcases ht with rfl | rfl | rfl
  · simpa using h.2.1 position hposition
  · simpa using h.2.2.1 position hposition
  · simpa using h.2.2.2.1 position hposition

/-- Representation gives the selected head position on each of the three tapes. -/
theorem represents_head_get {N : NTM 1} {assignment : Assignment} {positions time : ℕ}
    {configuration : Cfg 1 N.Q} (h : Represents N assignment positions time configuration)
    {tape : ℕ} (htape : tape < 3) :
    assignment.get (vHead time tape
      (if tape = 0 then configuration.input.head else if tape = 1 then
        (configuration.work 0).head else configuration.output.head)) = true := by
  have ht : tape = 0 ∨ tape = 1 ∨ tape = 2 := by omega
  rcases ht with rfl | rfl | rfl
  · simpa using h.2.2.2.2.1
  · simpa using h.2.2.2.2.2.1
  · simpa using h.2.2.2.2.2.2

/-- The trace and exactly-one constraints determine every in-range cell-symbol variable. -/
theorem tableau_cell_agree (N : NTM 1) (first second : Assignment) (steps : ℕ)
    (input : List Bool) (hfirst : CNF.eval first (tableauCNF N steps input) = true)
    (hsecond : CNF.eval second (tableauCNF N steps input) = true)
    (hchoices : ∀ time < steps, first.get (vChoice time) = second.get (vChoice time))
    {time tape position symbol : ℕ} (htime : time ≤ steps) (htape : tape < 3)
    (hposition : position ≤ steps + input.length + 1) (hsymbol : symbol < 4) :
    first.get (vCell time tape position symbol) = second.get (vCell time tape position symbol) := by
  have hrepFirst := represents_of_tableau_eval N first steps input hfirst time htime
  have hrepSecond := represents_of_tableau_eval N second steps input hsecond time htime
  rw [← tableau_trace_eq N first second steps input hchoices time htime] at hrepSecond
  have hreadFirst := represents_cell_get hrepFirst htape hposition
  have hreadSecond := represents_cell_get hrepSecond htape hposition
  have honeFirst := (oneHotCells_sat 1 steps (steps + input.length + 1) first).mp
    ((tableauCNF_eval_split N steps input first).mp hfirst).2.1 time htime tape htape position
      hposition
  have honeSecond := (oneHotCells_sat 1 steps (steps + input.length + 1) second).mp
    ((tableauCNF_eval_split N steps input second).mp hsecond).2.1 time htime tape htape position
      hposition
  refine oneHot_assignments_agree honeFirst honeSecond ?_ hreadFirst hreadSecond ?_
  · exact List.mem_map.mpr ⟨_, List.mem_range.mpr (symIdx_lt _), rfl⟩
  · exact List.mem_map.mpr ⟨symbol, List.mem_range.mpr hsymbol, rfl⟩

/-- The trace and exactly-one constraints determine every in-range head variable. -/
theorem tableau_head_agree (N : NTM 1) (first second : Assignment) (steps : ℕ)
    (input : List Bool) (hfirst : CNF.eval first (tableauCNF N steps input) = true)
    (hsecond : CNF.eval second (tableauCNF N steps input) = true)
    (hchoices : ∀ time < steps, first.get (vChoice time) = second.get (vChoice time))
    {time tape position : ℕ} (htime : time ≤ steps) (htape : tape < 3)
    (hposition : position ≤ steps + input.length + 1) :
    first.get (vHead time tape position) = second.get (vHead time tape position) := by
  have hrepFirst := represents_of_tableau_eval N first steps input hfirst time htime
  have hrepSecond := represents_of_tableau_eval N second steps input hsecond time htime
  rw [← tableau_trace_eq N first second steps input hchoices time htime] at hrepSecond
  have hreadFirst := represents_head_get hrepFirst htape
  have hreadSecond := represents_head_get hrepSecond htape
  have honeFirst := (oneHotHeads_sat 1 steps (steps + input.length + 1) first).mp
    ((tableauCNF_eval_split N steps input first).mp hfirst).2.2.1 time htime tape htape
  have honeSecond := (oneHotHeads_sat 1 steps (steps + input.length + 1) second).mp
    ((tableauCNF_eval_split N steps input second).mp hsecond).2.2.1 time htime tape htape
  refine oneHot_assignments_agree honeFirst honeSecond ?_ hreadFirst hreadSecond ?_
  · apply List.mem_map.mpr
    refine ⟨_, List.mem_range.mpr ?_, rfl⟩
    have hb := trace_heads_le N (fun t => first.get (vChoice t)) input time
    have ht : tape = 0 ∨ tape = 1 ∨ tape = 2 := by omega
    rcases ht with rfl | rfl | rfl <;> norm_num <;> omega
  · exact List.mem_map.mpr ⟨position, List.mem_range.mpr (by omega), rfl⟩

end Permanents
