import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualWorkerBounds
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordStack

/-! # Realizing an indexed source run inside the earlier-record controller -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- A virtual configuration retains the dummy tape from its last transition. -/
structure VirtualWorkerState {k : ℕ} (M : TM k) where
  /-- The current virtual work-tape configuration. -/
  configuration : VirtualInputCfg k M.Q
  /-- The dummy input tape retained from the last transition. -/
  lastInput : Tape

/-- The first machine state contains an empty dummy input tape. -/
def VirtualWorkerState.init {k : ℕ} (M : TM k) : VirtualWorkerState M :=
  ⟨VirtualInputCfg.init M, Tape.init []⟩

/-- A compact simulation step records the source state and the previous dummy input tape. -/
def VirtualWorkerState.step {k : ℕ} {M : TM k} (state : VirtualWorkerState M) (symbol : Γ) :
    Option (VirtualWorkerState M) :=
  (state.configuration.step M symbol).map fun cfg =>
    ⟨cfg, (windowAdvance M (state.configuration.withSymbol symbol)).input⟩

/-- Record a virtual machine step using the immutable indexed symbol function. -/
def VirtualWorkerState.reaches {k : ℕ} {M : TM k} (cells : ℕ → Γ) :
    VirtualWorkerState M → VirtualWorkerState M → Prop :=
  Relation.ReflTransGen fun old new => old.step (cells old.configuration.inputHead) = some new

/-- Each virtual source run extends to a complete machine run with the retained dummy tapes. -/
theorem VirtualWorkerState.reaches_of_source {k : ℕ} {M : TM k} {cells : ℕ → Γ}
    {cfg : VirtualInputCfg k M.Q} (reach : VirtualInputCfg.reaches M cells (VirtualInputCfg.init
      M) cfg) :
    ∃ worker : VirtualWorkerState M, worker.configuration = cfg ∧
      reaches cells (init M) worker := by
  induction reach with
  | refl => exact ⟨init M, rfl, Relation.ReflTransGen.refl⟩
  | @tail before after _ localStep ih =>
    obtain ⟨worker, he, hr⟩ := ih
    let sym := cells before.inputHead
    let next : VirtualWorkerState M := ⟨after, (windowAdvance M (before.withSymbol sym)).input⟩
    have hnext : worker.step (cells worker.configuration.inputHead) = some next := by
      unfold step next sym
      rw [he]
      rw [show before.step M (cells before.inputHead) = some after from localStep]
      rfl
    exact ⟨next, rfl, hr.tail hnext⟩

end RelativizedClasses
