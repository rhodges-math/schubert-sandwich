import SchubertSandwich.RelativizedClasses.VerdictMachine
import Complexitylib.Classes.P

/-!
# From deterministic decision to a Boolean function

A deterministic decider followed by output normalization computes its characteristic bit.
The conversion preserves the work-tape bank and at most doubles the transition bound.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open Complexity.TM
open scoped Classical

/-- Run a deterministic decider and terminate its output immediately after the verdict bit. -/
def decisionFlagMachine {n : ℕ} (machine : TM n) : TM n :=
  seqTM machine (verdictMachine n)

/-- The normalized decider computes its characteristic bit within twice its time plus five. -/
theorem decisionFlagMachine_computes {n : ℕ} (machine : TM n) {language : Language}
    {time : ℕ → ℕ} (hdecides : machine.DecidesInTime language time) :
    (decisionFlagMachine machine).ComputesInTime (fun x => [decide (x ∈ language)])
      (fun m => 2 * time m + 5) := by
  intro x
  let pre : Complexity.TapePred n := fun input work output =>
    input = Tape.init (x.map Γ.ofBool) ∧ work = (fun _ => Tape.init []) ∧
      output = Tape.init []
  let mid : Complexity.TapePred n := fun _ _ output => output.StartInvariant ∧
    output.head ≤ time x.length ∧ output.cells 1 = Γ.ofBool (decide (x ∈ language))
  have hfirst : machine.HoareTime pre mid (time x.length) := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    obtain ⟨final, steps, hsteps, hreach, hhalt, haccept, hreject⟩ := hdecides x
    refine ⟨final, steps, hsteps, hreach, hhalt, ?_, ?_, ?_⟩
    · exact ⟨output_cells_zero_eq_start_of_reachesIn hreach rfl,
        output_cells_ne_start_of_reachesIn hreach Tape.init_nil_cells_ne_start⟩
    · have hhead := machine.output_head_reachesIn_bound hreach
      have hsmall : final.output.head ≤ steps := by
        simpa only [TM.initCfg, Cfg.init, Tape.init_head, zero_add] using hhead
      exact hsmall.trans hsteps
    · by_cases hx : x ∈ language
      · simpa [hx, Γ.ofBool] using haccept hx
      · simpa [hx, Γ.ofBool] using hreject hx
  have htransition : ∀ input work output, mid input work output →
      (transitionTape output).StartInvariant ∧
        (transitionTape output).head ≤ time x.length + 1 ∧
        (transitionTape output).cells 1 = Γ.ofBool (decide (x ∈ language)) := by
    rintro input work output ⟨hinvariant, hhead, hbit⟩
    have hcells := transitionTape_cells output hinvariant.2
    refine ⟨?_, head_transitionTape_le hinvariant.1 hhead, ?_⟩
    · simpa only [Tape.StartInvariant, hcells] using hinvariant
    · simpa only [hcells] using hbit
  have hcombined := seqTM_hoareTime machine (verdictMachine n) hfirst htransition
    (verdictMachine_hoareTime n (time x.length + 1) (decide (x ∈ language)))
  obtain ⟨final, steps, hsteps, hreach, hhalt, hout⟩ :=
    hcombined (Tape.init (x.map Γ.ofBool)) (fun _ => Tape.init []) (Tape.init [])
      ⟨rfl, rfl, rfl⟩
  refine ⟨final, steps, ?_, hreach, hhalt, hout⟩
  change steps ≤ time x.length + 1 + (time x.length + 1 + 3) at hsteps
  change steps ≤ 2 * time x.length + 5
  omega

end RelativizedClasses
