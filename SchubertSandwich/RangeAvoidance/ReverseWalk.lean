import SchubertSandwich.RangeAvoidance.Iteration
import SchubertSandwich.RangeAvoidance.TreeLeast
import Mathlib.Data.List.GetD

/-!
# Least-predecessor reverse walks

The reversed emitted bits determine successive predecessor searches from a final state. A complete
successful reverse walk gives a preimage of the iterated map, so an omitted output forces a failure.
-/

namespace RangeAvoidance

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Follow least predecessors, reading the emitted bits in reverse chronological order. -/
def reverseWalk (c : α → α × Bool) (state : α) : List Bool → Option α
  | [] => some state
  | bit :: bits => (leastPreimage c (state, bit)).bind fun previous => reverseWalk c previous bits

/-- A completed reverse walk supplies a preimage of the final state and all reversed bits. -/
theorem reverseWalk_sound (c : α → α × Bool) (bits : List Bool) (state start : α)
    (hwalk : reverseWalk c state bits = some start) :
    iterateData c start bits.length = (state, bits) := by
  induction bits generalizing state with
  | nil =>
      have hstate : state = start := Option.some.inj hwalk
      subst state
      rfl
  | cons bit bits ih =>
      cases hprevious : leastPreimage c (state, bit) with
      | none =>
          simp only [reverseWalk, hprevious, Option.bind_none] at hwalk
          cases hwalk
      | some previous =>
          have htail : reverseWalk c previous bits = some start := by
            simpa only [reverseWalk, hprevious, Option.bind_some] using hwalk
          have hmap := ((leastPreimage_eq_some_iff c (state, bit) previous).mp hprevious).1
          rw [List.length_cons, iterateData_succ, ih previous htail]
          simp only [iterationStep, hmap]

/-- A value omitted by the iterated map cannot have a completely successful reverse walk. -/
theorem reverseWalk_eq_none_of_omitted {m : ℕ}
    (c : List.Vector Bool m → List.Vector Bool m × Bool) (state bits : List.Vector Bool m)
    (homitted : ∀ start, iteratedMap c start ≠ (state, bits)) :
    reverseWalk c state bits.val = none := by
  cases hwalk : reverseWalk c state bits.val with
  | none => rfl
  | some start =>
      have hdata := reverseWalk_sound c bits.val state start hwalk
      rw [bits.property] at hdata
      exact False.elim (homitted start ((iteratedMap_eq_iff c start state bits).mpr hdata))

/-- A stopping stage and the fixed-length state trace of a reverse walk. -/
@[ext]
structure ReverseWalkRecord (α : Type*) where
  /-- The first stage where no predecessor exists, or the number of steps after success. -/
  stop : ℕ
  /-- Initial and subsequent states, padded after a failure by the prescribed label. -/
  states : List α
  deriving DecidableEq

/-- Compute the unique least reverse trace, padding every state after its first failure. -/
def reverseRecord (c : α → α × Bool) (padding state : α) : List Bool → ReverseWalkRecord α
  | [] => ⟨0, [state]⟩
  | bit :: bits =>
      match leastPreimage c (state, bit) with
      | none => ⟨0, state :: List.replicate (bits.length + 1) padding⟩
      | some previous =>
          let rest := reverseRecord c padding previous bits
          ⟨rest.stop + 1, state :: rest.states⟩

/-- Every reverse record stores one more state label than the number of reverse steps. -/
theorem reverseRecord_length (c : α → α × Bool) (padding state : α) (bits : List Bool) :
    (reverseRecord c padding state bits).states.length = bits.length + 1 := by
  induction bits generalizing state with
  | nil => rfl
  | cons bit bits ih =>
      cases h : leastPreimage c (state, bit) with
      | none => simp only [reverseRecord, h, List.length_cons, List.length_replicate]
      | some previous =>
          simpa only [reverseRecord, h, List.length_cons] using congrArg Nat.succ (ih previous)

/-- The stopping stage never exceeds the number of available reverse bits. -/
theorem reverseRecord_stop_le (c : α → α × Bool) (padding state : α) (bits : List Bool) :
    (reverseRecord c padding state bits).stop ≤ bits.length := by
  induction bits generalizing state with
  | nil => exact le_rfl
  | cons bit bits ih =>
      cases h : leastPreimage c (state, bit) with
      | none => simp only [reverseRecord, h]; exact Nat.zero_le _
      | some previous =>
          simpa only [reverseRecord, h, List.length_cons] using Nat.succ_le_succ (ih previous)

/-- A record reaches the end exactly when the reverse walk succeeds. -/
theorem reverseRecord_stop_eq_iff (c : α → α × Bool) (padding state : α) (bits : List Bool) :
    (reverseRecord c padding state bits).stop = bits.length ↔
      ∃ start, reverseWalk c state bits = some start := by
  induction bits generalizing state with
  | nil => exact ⟨fun _ => ⟨state, rfl⟩, fun _ => rfl⟩
  | cons bit bits ih =>
      cases h : leastPreimage c (state, bit) with
      | none => simp [reverseRecord, reverseWalk, h]
      | some previous =>
          simpa only [reverseRecord, reverseWalk, h, Option.bind_some, List.length_cons,
            Nat.add_right_cancel_iff] using ih previous

/-- An omitted iterated value produces a failure before all reverse bits have been consumed. -/
theorem reverseRecord_stop_lt_of_omitted {m : ℕ}
    (c : List.Vector Bool m → List.Vector Bool m × Bool)
    (padding state bits : List.Vector Bool m)
    (homitted : ∀ start, iteratedMap c start ≠ (state, bits)) :
    (reverseRecord c padding state bits.val).stop < m := by
  have hnone := reverseWalk_eq_none_of_omitted c state bits homitted
  have hle := reverseRecord_stop_le c padding state bits.val
  have hne : (reverseRecord c padding state bits.val).stop ≠ bits.val.length := by
    intro heq
    obtain ⟨start, hstart⟩ := (reverseRecord_stop_eq_iff c padding state bits.val).mp heq
    rw [hnone] at hstart
    cases hstart
  rw [bits.property] at hle hne
  omega

end RangeAvoidance
