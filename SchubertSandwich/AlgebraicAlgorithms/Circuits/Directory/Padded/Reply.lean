import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.Offers

/-! # Exact responses to the original typed queries of the padded family -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Both query forms use the common raw parser. -/
def paddedQueryFields {circuit : ParallelBitCircuit} (query : ParallelDescriptionQuery circuit) :
    Option (List Bool × List Bool) :=
  match query with
  | .dimensions => none
  | .instruction layer wire => some (layer.val.bits, wire.val.bits)

/-- Typed query encoding agrees with the installed parser. -/
theorem paddedQueryFields_code {circuit : ParallelBitCircuit} (query : ParallelDescriptionQuery
    circuit) :
    directoryQueryWord (paddedQueryFields query) = query.code := by
  cases query <;> rfl

namespace PaddedDirectoryMachines

variable {family : List Bool → LayerSchedule} {h : LayerDirectory family} {power : ℕ}

/-- The dispatcher never needs more than one of the two response windows. -/
theorem reply (m : PaddedDirectoryMachines h power) (shape : List Bool)
    (query : ParallelDescriptionQuery (directoryPaddedSchedule family power shape).circuit)
    {inputLength cap : ℕ} (first : MachineTapes m.count) (ready : RegisterFrameReady first
      inputLength cap)
    (prepared : m.Prepared first shape (paddedQueryFields query)) (budget : m.Budget shape cap) :
    ∃ finish, WorkspaceBetween (registerTagTM (m.parsed 1) 1 m.branch) first finish inputLength
      (4 * cap + 8) ∧ finish.output.HasOutput query.answer := by
  let data := paddedQueryFields query
  let entry := advanceTagFrame first (m.parsed 1) 1
  let B := paddedDirectorySpace family power shape
  let A := directoryPaddingBase family shape
  have tag : first.work (m.parsed 1) = registerWord [data.isSome] := prepared.raw 1
  have large : 192 * B ≤ cap := budget.parser
  have Bpositive : 0 < B := by unfold B paddedDirectorySpace ParallelBitCircuit.addressSpace; omega
  have capPos : 2 ≤ cap := by omega
  have entryReady := ready.advanceOne (m.parsed 1) data.isSome tag capPos
  have answer : ∃ finish, WorkspaceBetween (m.branch [data.isSome]) entry finish inputLength
      (4 * cap + 7) ∧ finish.Parked ∧ finish.output.HasOutput query.answer := by
    cases query with
    | dimensions =>
      obtain ⟨baseCode, prefixCode, oneCode, blank⟩ := m.dimensionsOffer first shape prepared
      obtain ⟨localFinish, run, parked, code⟩ := paddedDimensions_between power A
        (directoryDimensionsPrefix (family shape)) (entry.atSlots m.dimSlots)
        (entryReady.atSlots _) baseCode prefixCode oneCode blank budget.exponent budget.dimensions
      let finish := localFinish.embed m.dimSlots entry.work
      have wrote : finish.output.HasOutput
          (directoryPaddedSchedule family power shape).circuit.dimensions := by
        rw [directoryPaddedDimensions_eq]
        exact code
      exact ⟨finish, (run.onSlots entryReady (by omega)).mono (by omega),
        MachineTapes.parked_embed parked entryReady.parked _, wrote⟩
    | instruction layer wire =>
      have stored := m.gateOffer first shape layer.val wire.val prepared
      have wireSize : wire.val.bits.length ≤ B := by
        rw [Nat.size_eq_bits_len]
        have le := Nat.size_le_size wire.isLt.le
        unfold B paddedDirectorySpace ParallelBitCircuit.addressSpace
        omega
      have cutSize : (family shape).width.size ≤ B := by
        have width := directoryPaddedWidth_leavesRoom family power shape
        have le := Nat.size_le_size width
        change (family shape).width.size ≤ 1 + shape.length + (family shape).depth.size +
          (directoryPaddedWidth family power shape).size
        omega
      have suffixSize : (PaddedGateMachines.highWord (family := family) shape wire.val).length
        ≤ B := by
        simp only [PaddedGateMachines.highWord, List.length_drop]
        omega
      have lowSize : (PaddedGateMachines.lowWord (family := family) shape wire.val).length ≤
          (family shape).width.size := by
        rw [PaddedGateMachines.lowWord, addressAtWidth_eq, Nat.length_toBitsLE]
      have packetSize := directoryCompactPacket_length family shape layer _ lowSize
      have work := budget.originalTime _ packetSize
      obtain ⟨localFinish, run, parked, code⟩ := m.gate.between power shape layer wire
        (entry.atSlots m.gateSlots) (entryReady.atSlots _) stored (by omega) (by omega)
        (budget.flagTime _ suffixSize) (budget.flagTime _ cutSize) work.1 work.2
      let finish := localFinish.embed m.gateSlots entry.work
      exact ⟨finish, run.onSlots entryReady (by omega), MachineTapes.parked_embed parked
        entryReady.parked _, code⟩
  obtain ⟨finish, run, parked, output⟩ := answer
  exact ⟨finish, directoryBranch_between (m.parsed 1) m.branch first finish data.isSome ready tag
    capPos (by omega) parked run, output⟩

end PaddedDirectoryMachines

end RelativizedClasses
