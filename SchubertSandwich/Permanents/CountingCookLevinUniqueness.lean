import SchubertSandwich.Permanents.CountingCookLevinAtoms

/-!
# Uniqueness of tableau state variables

The existing tableau represents its complete trace under the recorded choice bits. Equal choices
give the same trace, and the one-hot state constraints then fix every state variable uniquely.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- A satisfied tableau represents every configuration in its recorded computation trace. -/
theorem represents_of_tableau_eval (N : NTM 1) (assignment : Assignment)
    (steps : ℕ) (input : List Bool)
    (hsat : CNF.eval assignment (tableauCNF N steps input) = true)
    (time : ℕ) (htime : time ≤ steps) :
    Represents N assignment (steps + input.length + 1) time
      (N.trace time (fun i => assignment.get (vChoice i.val)) (N.initCfg input)) := by
  obtain ⟨_, _, hheads, hstart, hframe, hactive, _⟩ :=
    (tableauCNF_eval_split N steps input assignment).mp hsat
  exact represents_trace N assignment steps input hstart hframe hheads hactive time htime

/-- Equal recorded choice bits give exactly the same bounded trace. -/
theorem tableau_trace_eq (N : NTM 1) (first second : Assignment) (steps : ℕ)
    (input : List Bool) (hchoices : ∀ time < steps, first.get (vChoice time) =
      second.get (vChoice time)) (time : ℕ) (htime : time ≤ steps) :
    N.trace time (fun i => first.get (vChoice i.val)) (N.initCfg input) =
      N.trace time (fun i => second.get (vChoice i.val)) (N.initCfg input) := by
  congr 1
  funext i
  exact hchoices i.val (i.isLt.trans_le htime)

/-- The trace and exactly-one constraints determine every in-range state variable. -/
theorem tableau_state_agree (N : NTM 1) (first second : Assignment) (steps : ℕ)
    (input : List Bool) (hfirst : CNF.eval first (tableauCNF N steps input) = true)
    (hsecond : CNF.eval second (tableauCNF N steps input) = true)
    (hchoices : ∀ time < steps, first.get (vChoice time) = second.get (vChoice time))
    {time state : ℕ} (htime : time ≤ steps) (hstate : state < Fintype.card N.Q) :
    first.get (vState time state) = second.get (vState time state) := by
  have hrepFirst := represents_of_tableau_eval N first steps input hfirst time htime
  have hrepSecond := represents_of_tableau_eval N second steps input hsecond time htime
  rw [← tableau_trace_eq N first second steps input hchoices time htime] at hrepSecond
  have honeFirst := (oneHotStates_sat N steps first).mp
    ((tableauCNF_eval_split N steps input first).mp hfirst).1 time htime
  have honeSecond := (oneHotStates_sat N steps second).mp
    ((tableauCNF_eval_split N steps input second).mp hsecond).1 time htime
  refine oneHot_assignments_agree honeFirst honeSecond ?_ hrepFirst.1 hrepSecond.1 ?_
  · exact List.mem_map.mpr ⟨_, List.mem_range.mpr (stateIdx_lt N _), rfl⟩
  · exact List.mem_map.mpr ⟨state, List.mem_range.mpr hstate, rfl⟩

end Permanents
