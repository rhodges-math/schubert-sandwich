import SchubertSandwich.RelativizedClasses.CircuitIteration.OracleBootLayout
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutSlotBounds

/-! # Startup callbacks use disjoint scratch and preserve the active block -/

namespace RelativizedClasses.CircuitIteration.OracleBootLayout

open Complexity Complexity.TM

variable {query : List Bool → List Bool} {advance : Bool → List Bool → List Bool}
  {op : PackedOracleTransforms query advance} {bound : Polynomial ℕ}
  (s : OracleBootLayout op bound)

/-- The active tapes occupy the leading block without an offset. -/
@[simp]
theorem active_val (i : Fin op.tapeCount) : (s.activeSlots i).val = i.val := rfl

/-- The header is the first register after the active block. -/
@[simp]
theorem header_val : s.headerTape.val = op.tapeCount := rfl

/-- The clipped copy is the second startup register. -/
@[simp]
theorem raw_val : s.rawTape.val = op.tapeCount + 1 := rfl

/-- The capped copier reads its quota from the third startup register. -/
@[simp]
theorem quota_val : s.quotaTape.val = op.tapeCount + 2 := rfl

/-- The quota callback writes to its separate output register. -/
@[simp]
theorem quotaRaw_val : s.quotaRawTape.val = op.tapeCount + 3 := rfl

/-- The capacity callback writes to its separate output register. -/
@[simp]
theorem capacityRaw_val : s.capacityRawTape.val = op.tapeCount + 4 := rfl

/-- The seed callback writes to its separate output register. -/
@[simp]
private theorem seedRaw_val : s.seedRawTape.val = op.tapeCount + 5 := rfl

/-- Only the designated virtual input is populated when the quota transform starts. -/
@[simp]
theorem quotaSlots_input : s.quotaSlots (callbackInputTape s.quota.workCount) = s.headerTape :=
  registerSlots_input ..

/-- The capacity transform reads the same header and its own fresh scratch. -/
@[simp]
theorem capacitySlots_input : s.capacitySlots (callbackInputTape s.capacity.workCount) =
  s.headerTape :=
  registerSlots_input ..

/-- The seed transform reads the clipped input. -/
@[simp]
theorem seedSlots_input : s.seedSlots (callbackInputTape s.seed.workCount) = s.rawTape :=
  registerSlots_input ..

/-- The allocated quota block is disjoint from the destination and other transforms. -/
theorem quotaSlots_range {i : Fin s.count} (h : i ∈ Set.range s.quotaSlots) :
    i = s.headerTape ∨ i = s.quotaRawTape ∨
      op.tapeCount + 6 ≤ i.val ∧ i.val < op.tapeCount + 6 + s.quota.workCount :=
  registerSlots_range_bound h

/-- The capacity transform uses the next disjoint scratch block. -/
theorem capacitySlots_range {i : Fin s.count} (h : i ∈ Set.range s.capacitySlots) :
    i = s.headerTape ∨ i = s.capacityRawTape ∨
      op.tapeCount + 6 + s.quota.workCount ≤ i.val ∧
      i.val < op.tapeCount + 6 + s.quota.workCount + s.capacity.workCount :=
  registerSlots_range_bound h

/-- The seed transform uses the last scratch block. -/
theorem seedSlots_range {i : Fin s.count} (h : i ∈ Set.range s.seedSlots) :
    i = s.rawTape ∨ i = s.seedRawTape ∨
      op.tapeCount + 6 + s.quota.workCount + s.capacity.workCount ≤ i.val :=
  (registerSlots_range_bound h).imp_right (Or.imp_right And.left)

/-- A quota callback slot lies outside the active state block. -/
theorem quotaSlots_low {i : Fin s.count} (used : i ∈ Set.range s.quotaSlots) :
    op.tapeCount ≤ i.val := by
  exact (s.quotaSlots_range used).elim (fun h => by simp [h])
    (fun h => h.elim (fun e => by simp [e]) (fun e => by omega))

/-- A capacity callback slot lies outside the active state block. -/
theorem capacitySlots_low {i : Fin s.count} (used : i ∈ Set.range s.capacitySlots) :
    op.tapeCount ≤ i.val := by
  exact (s.capacitySlots_range used).elim (fun h => by simp [h])
    (fun h => h.elim (fun e => by simp [e]) (fun e => by omega))

/-- A seed callback slot lies outside the active state block. -/
theorem seedSlots_low {i : Fin s.count} (used : i ∈ Set.range s.seedSlots) :
    op.tapeCount ≤ i.val := by
  exact (s.seedSlots_range used).elim (fun h => by simp [h])
    (fun h => h.elim (fun e => by simp [e]) (fun e => by omega))

end RelativizedClasses.CircuitIteration.OracleBootLayout
