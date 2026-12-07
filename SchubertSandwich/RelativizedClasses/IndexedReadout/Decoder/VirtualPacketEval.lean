import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordController
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualPacketStart

/-! # Reuse a source bit machine inside one phase of the record decoder -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- Additional phase metadata is attached to the current machine and saved callers, not to
children. -/
def RecordAction.wrapWorker (wrap : List Bool → List Bool) :
    RecordAction (List Bool) → RecordAction (List Bool)
  | .answer b => .answer b
  | .next packet => .next (wrap packet)
  | .request child saved => .request child (wrap saved)

/-- Adapt the three action tags to a phase whose frame embeds the packet. -/
def wrapVirtualPacketAction (wrap : List Bool → List Bool) (word : List Bool) : List Bool :=
  ((RecordAction.decode word).wrapWorker wrap).code id

private theorem VirtualWorkerState.running_of_step {k : ℕ} {M : TM k}
    {old next : VirtualWorkerState M} {symbol : Γ} (step : old.step symbol = some next) :
    old.configuration.state ≠ M.qhalt := by
  intro h
  simp [VirtualWorkerState.step, VirtualInputCfg.step, h] at step

end RelativizedClasses

