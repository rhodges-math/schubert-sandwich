import Complexitylib.Models.TuringMachine

/-!
# Equality transport of tape counts

Equal natural tape counts describe the same machine and configurations. Transporting a computation
across that equality preserves every tape and the number of transitions.
-/

namespace RelativizedClasses

open Complexity

/-- Transport a deterministic machine along an equality of its work-tape count. -/
def transportMachine {n m : ℕ} (h : n = m) (machine : TM n) : TM m := h ▸ machine

/-- Transport a machine configuration along the same equality of tape counts. -/
def transportConfiguration {n m : ℕ} (h : n = m) (machine : TM n)
    (configuration : Cfg n machine.Q) : Cfg m (transportMachine h machine).Q := by
  subst m
  exact configuration

/-- Equality transport leaves the input tape unchanged. -/
theorem transportConfiguration_input {n m : ℕ} (h : n = m) (machine : TM n)
    (configuration : Cfg n machine.Q) :
    (transportConfiguration h machine configuration).input = configuration.input := by
  subst m
  rfl

/-- Equality transport leaves the output tape unchanged. -/
theorem transportConfiguration_output {n m : ℕ} (h : n = m) (machine : TM n)
    (configuration : Cfg n machine.Q) :
    (transportConfiguration h machine configuration).output = configuration.output := by
  subst m
  rfl

/-- A transported work tape has the same cells and head at the corresponding finite index. -/
theorem transportConfiguration_work {n m : ℕ} (h : n = m) (machine : TM n)
    (configuration : Cfg n machine.Q) (i : Fin m) :
    (transportConfiguration h machine configuration).work i =
      configuration.work (Fin.cast h.symm i) := by
  subst m
  rfl

/-- The initialized configuration commutes with tape-count transport. -/
theorem transportConfiguration_init {n m : ℕ} (h : n = m) (machine : TM n)
    (x : List Bool) :
    transportConfiguration h machine (machine.initCfg x) =
      (transportMachine h machine).initCfg x := by
  subst m
  rfl

/-- Tape-count equality preserves a deterministic run with its exact transition count. -/
theorem transportMachine_reachesIn {n m : ℕ} (h : n = m) (machine : TM n)
    {steps : ℕ} {start finish : Cfg n machine.Q} (hrun : machine.reachesIn steps start finish) :
    (transportMachine h machine).reachesIn steps
      (transportConfiguration h machine start) (transportConfiguration h machine finish) := by
  subst m
  exact hrun

/-- Tape-count equality preserves the halt state. -/
theorem transportMachine_halted {n m : ℕ} (h : n = m) (machine : TM n)
    {configuration : Cfg n machine.Q} (hhalt : machine.halted configuration) :
    (transportMachine h machine).halted (transportConfiguration h machine configuration) := by
  subst m
  exact hhalt

end RelativizedClasses
