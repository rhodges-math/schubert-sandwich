import SchubertSandwich.RelativizedClasses.CircuitIteration.OracleBootWords
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.CopyPairPrefix
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.CopyCappedInput
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.PreparedReadoutDecision
import SchubertSandwich.RelativizedClasses.NatOracleInitialization
import SchubertSandwich.RelativizedClasses.NatOraclePlacement

/-! # Separate placement of bounded initialization and active oracle registers -/

namespace RelativizedClasses.CircuitIteration

open Complexity Complexity.TM

noncomputable section

/-- Three short transforms use disjoint work blocks before the oracle loop begins. -/
structure OracleBootLayout {query : List Bool → List Bool} {advance : Bool → List Bool → List Bool}
    (op : PackedOracleTransforms query advance) (bound : Polynomial ℕ) where
  /-- Write the maximum number of input cells to copy. -/
  quota : RegisterTransform (fun x => List.replicate (oracleBootBound bound x + 1) true)
  /-- Park the reusable oracle-loop capacity. -/
  capacity : RegisterTransform (fun x => List.replicate (op.capacity (oracleBootBound bound x))
    true)
  /-- Write the initial packet or the terminal false result on an overlong input. -/
  seed : RegisterTransform (oracleBootSeed bound)

namespace OracleBootLayout

variable {query : List Bool → List Bool} {advance : Bool → List Bool → List Bool}
  {op : PackedOracleTransforms query advance} {bound : Polynomial ℕ}

/-- Build the setup from the proved FP transformations. -/
def standard (op : PackedOracleTransforms query advance) (bound : Polynomial ℕ) :
    OracleBootLayout op bound :=
  ⟨registerTransform ((oracleBootBound_unary bound).add (.const 1)).mem_FP,
    registerTransform (op.capacity_unary (oracleBootBound_unary bound)).mem_FP,
    registerTransform (oracleBootSeed_mem_FP bound)⟩

variable (s : OracleBootLayout op bound)

/-- The oracle-loop block and separate boot registers occupy one fixed finite tape layout. -/
def count : ℕ := op.tapeCount + 6 + s.quota.workCount + s.capacity.workCount + s.seed.workCount

/-- Placement of the oracle loop before all startup scratch. -/
def activeSlots : Fin op.tapeCount ↪ Fin s.count :=
  ⟨Fin.castLE (by unfold count; omega), fun _ _ h => Fin.ext (congrArg (Fin.val : Fin s.count → ℕ)
    h)⟩

private def bootRegister (offset : Fin 6) : Fin s.count :=
  ⟨op.tapeCount + offset.val, by unfold count; have := offset.isLt; omega⟩

/-- The short intact two-field prefix. -/
abbrev headerTape : Fin s.count := s.bootRegister 0
/-- The clipped copy of the raw input. -/
abbrev rawTape : Fin s.count := s.bootRegister 1
/-- The unary number of input cells permitted in the second pass. -/
abbrev quotaTape : Fin s.count := s.bootRegister 2
/-- The quota transform's output before parking. -/
abbrev quotaRawTape : Fin s.count := s.bootRegister 3
/-- The capacity transform's output before parking. -/
abbrev capacityRawTape : Fin s.count := s.bootRegister 4
/-- The seed transform's output before parking. -/
abbrev seedRawTape : Fin s.count := s.bootRegister 5

/-- The quota transform uses the prefix word and its own scratch block. -/
def quotaSlots : Fin (s.quota.workCount + 2) ↪ Fin s.count :=
  registerSlots (op.tapeCount + 6) (by unfold count; omega) s.headerTape s.quotaRawTape
    (by
      intro h
      have := congrArg Fin.val h
      change op.tapeCount + 0 = op.tapeCount + 3 at this
      omega)
    (by change op.tapeCount + 0 < _; omega) (by change op.tapeCount + 3 < _; omega)

/-- The capacity transform reads the same header with a fresh work block. -/
def capacitySlots : Fin (s.capacity.workCount + 2) ↪ Fin s.count :=
  registerSlots (op.tapeCount + 6 + s.quota.workCount) (by unfold count; omega)
    s.headerTape s.capacityRawTape
    (by
      intro h
      have := congrArg Fin.val h
      change op.tapeCount + 0 = op.tapeCount + 4 at this
      omega)
    (by change op.tapeCount + 0 < _; omega) (by change op.tapeCount + 4 < _; omega)

/-- The seed transform reads the already clipped copy. -/
def seedSlots : Fin (s.seed.workCount + 2) ↪ Fin s.count :=
  registerSlots (op.tapeCount + 6 + s.quota.workCount + s.capacity.workCount)
    (by unfold count; omega) s.rawTape s.seedRawTape
    (by
      intro h
      have := congrArg Fin.val h
      change op.tapeCount + 1 = op.tapeCount + 5 at this
      omega)
    (by change op.tapeCount + 1 < _; omega) (by change op.tapeCount + 5 < _; omega)

/-- Read the two fields and rewind both heads bumped by the copy. -/
def readHeader : TM s.count :=
  seqTM (copyPairPrefixTM s.headerTape)
    (seqTM rewindInputTM (rewindWorkTM s.headerTape))

/-- After the capped read, rewind the input and the copied word. -/
def readCapped : TM s.count :=
  seqTM (copyCappedInputTM s.rawTape s.quotaTape)
    (seqTM rewindInputTM (rewindWorkTM s.rawTape))

/-- Startup runs once. The read-only input is never copied beyond the computed quota. -/
def parkedBoot : TM s.count :=
  seqTM s.readHeader
    (seqTM (transformRegisterTM s.quota s.quotaSlots s.quotaTape)
      (seqTM (transformRegisterTM s.capacity s.capacitySlots (s.activeSlots op.capacityTape))
        (seqTM s.readCapped
          (transformRegisterTM s.seed s.seedSlots (s.activeSlots op.stateTape)))))

/-- From the fresh configuration, one sentinel transition enters the parked startup. -/
def boot : TM s.count := seqTM skipTM s.parkedBoot

/-- The deterministic work-tape initialization is followed by the placed membership machine. -/
def machine : NatOracleMachine s.count := NatOracleMachine.prepend s.boot (op.loop.embedWork
  s.activeSlots)

end OracleBootLayout

end

end RelativizedClasses.CircuitIteration
