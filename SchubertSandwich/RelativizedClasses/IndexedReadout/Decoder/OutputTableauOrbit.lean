import SchubertSandwich.RelativizedClasses.CircuitIteration.BoundedMachineOrbit
import Complexitylib.Models.TuringMachine.OutputBounds
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # A polynomial-time transcriber has a polynomial-length bounded orbit -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- A polynomial-time string function has one polynomial time bound at all input lengths. -/
theorem exists_FP_clock {f : List Bool → List Bool} (hf : f ∈ FP) :
    ∃ (k : ℕ) (M : TM k) (p : Polynomial ℕ), M.ComputesInTime f p.eval := by
  obtain ⟨_, k, M, T, hM, hT⟩ := hf
  obtain ⟨p, hp⟩ := BigO.pow_polynomial_bound hT
  refine ⟨k, M, p, fun x => ?_⟩
  obtain ⟨final, time, htime, reaches, halted, houtput⟩ := hM x
  exact ⟨final, time, htime.trans (hp x.length), reaches, halted, houtput⟩

/-- The time-bounded transcriber fits every head and writable cell into a common finite window. -/
theorem outputTableauWindow_of_timeBound {k : ℕ} {M : TM k} {f : List Bool → List Bool}
    {T : ℕ → ℕ} (htime : M.ComputesInTime f T) (x : List Bool)
    {cfg : Cfg k M.Q} (hr : M.reaches (M.initCfg x) cfg) :
    FitsTableauWindow cfg (x.length + T x.length + 2) := by
  apply fitsTableauWindow_of_spaceBound (space := T x.length) _ hr
  intro reached trace
  obtain ⟨final, duration, budget, finish, halted, _⟩ := htime x
  obtain ⟨steps, prefixTrace⟩ := M.reaches_to_reachesIn trace
  have before := (M.reachesIn_le_halt prefixTrace finish halted).trans budget
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro tape
    have hwork := M.work_head_reachesIn_bound prefixTrace tape
    rw [M.initCfg_work_head_zero] at hwork
    exact (by simpa only [Nat.zero_add] using hwork : (reached.work tape).head ≤ steps).trans before
  · have hin := M.input_head_reachesIn_bound prefixTrace
    rw [M.initCfg_input_head_zero] at hin
    omega
  · have hout := M.output_head_reachesIn_bound prefixTrace
    rw [M.initCfg_output_head_zero] at hout
    omega

/-- Repeating the fixed-width successor until the time bound leaves the entire output word
on the finite row, with a blank delimiter and room for all payload cells. -/
theorem outputTableauOrbit_spec {k : ℕ} {M : TM k} {f : List Bool → List Bool}
    {T : ℕ → ℕ} (htime : M.ComputesInTime f T) (x : List Bool) :
    let time := T x.length
    let width := x.length + time + 2
    let ins := windowOrbitInstance M width x
    ∃ cfg, (f x).length ≤ time ∧
      cfg.output.HasOutput (f x) ∧
      ins.next^[time] ins.start = windowStateWires M cfg width := by
  dsimp only
  obtain ⟨final, duration, budget, trace, halted, output⟩ := htime x
  refine ⟨final, htime.output_length_le x, output, ?_⟩
  rw [windowOrbit_iterates M x (by omega) (fun _ h => outputTableauWindow_of_timeBound htime x h),
    M.runCfg_eq_of_reachesIn_halted trace halted budget]

end RelativizedClasses

