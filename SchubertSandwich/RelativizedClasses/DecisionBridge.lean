import Complexitylib.Classes.P
import SchubertSandwich.RelativizedClasses.DecisionMachine

/-!
# Boolean outputs and deterministic decision

A machine computing a single Boolean output already decides the corresponding language.
Conversely, normalizing a deterministic decider's output computes its Boolean characteristic flag.
-/

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- A polynomial-time Boolean flag decides its language in the machine class `P`. -/
theorem mem_P_of_fpPred {language : Language} (h : FPPred language) : language ∈ P := by
  obtain ⟨verdict, hflag, hcorrect⟩ := h
  obtain ⟨degree, tapes, machine, time, htime, hpoly⟩ := hflag
  refine Set.mem_iUnion.mpr ⟨degree, ?_⟩
  refine ⟨tapes, machine, time, ?_, hpoly⟩
  intro x
  obtain ⟨final, steps, hsteps, hreach, hhalt, hout⟩ := htime x
  have hfirst : final.output.cells 1 = Γ.ofBool (verdict x) := by
    simpa using hout.1 0 (by simp)
  refine ⟨final, steps, hsteps, hreach, hhalt, ?_, ?_⟩
  · intro hx
    simpa [Γ.ofBool, (hcorrect x).mp hx] using hfirst
  · intro hx
    have hfalse : verdict x = false := by
      cases hbit : verdict x
      · rfl
      · exact False.elim (hx ((hcorrect x).mpr hbit))
    simpa [Γ.ofBool, hfalse] using hfirst

/-- Every language in the machine class `P` has a polynomial-time Boolean flag. -/
theorem fpPred_of_mem_P {language : Language} (h : language ∈ P) : FPPred language := by
  obtain ⟨degree, hdegree⟩ := Set.mem_iUnion.mp h
  obtain ⟨tapes, machine, time, hdecides, hpoly⟩ := hdegree
  refine ⟨(fun x => decide (x ∈ language)), ?_, fun x => by simp; rfl⟩
  exact ⟨degree, tapes, decisionFlagMachine machine, (fun m => 2 * time m + 5),
    decisionFlagMachine_computes machine hdecides,
    BigO.add (BigO.const_mul_left 2 hpoly) (BigO.const_le_pow 5 degree)⟩

/-- Machine-defined polynomial-time decision and polynomial-time Boolean flags agree. -/
theorem mem_P_iff_fpPred (language : Language) : language ∈ P ↔ FPPred language :=
  ⟨fpPred_of_mem_P, mem_P_of_fpPred⟩

end RelativizedClasses
