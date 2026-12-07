import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.BooleanStackStep
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.CarriedRegisters

/-! # Repeated backward reads of the four-bit instruction bank -/

namespace RelativizedClasses

open Complexity

/-- Reserve the operands at zero and keep the preselected instructions beside the circuit. -/
def qeBooleanStackSeedGate (workerWidth wire : ℕ) : AddressedGate :=
  if wire < workerWidth then .constant false else .copy (wire - workerWidth)

/-- Initialize the stack to false and retain the indexed instruction registers. -/
abbrev qeBooleanStackRawSeed (source : LayerSchedule) (nodes : ℕ) : LayerSchedule :=
  let W := qeBooleanStackStepSchedule (nodes + 1)
  source.routeInto (bitSource (W.width + source.width)) (qeBooleanStackSeedGate W.width)

/-- The initial frame consists of one circuit array and all source registers. -/
theorem qeBooleanStackRawSeed_width (source : LayerSchedule) (nodes : ℕ) :
    (qeBooleanStackRawSeed source nodes).width = (qeBooleanStackStepSchedule (nodes + 1)).width
      + source.width :=
  max_eq_right (Nat.le_add_left _ _)

/-- Each round copies the old stack and loads one instruction from right to left. -/
def qeBooleanStackRoundLoad (nodes width round wire : ℕ) : AddressedGate :=
  let capacity := nodes + 1
  if wire < capacity then .copy wire
  else .copy (width + ((nodes - 1 - round) * 4 + (wire - capacity)))

/-- Route the old stack and the next backward instruction while retaining the instruction bank. -/
def qeBooleanStackRoundRoute (nodes round wire : ℕ) : AddressedGate :=
  let W := qeBooleanStackStepSchedule (nodes + 1)
  W.carryRoute (qeBooleanStackRoundLoad nodes W.width round) (fun k => .copy (W.width + k)) wire

/-- Run one stack transition per instruction in reverse prefix order. -/
abbrev qeBooleanStackRaw (source : LayerSchedule) (nodes : ℕ) : LayerSchedule :=
  let W := qeBooleanStackStepSchedule (nodes + 1)
  repeatedSchedule (qeBooleanStackRawSeed source nodes) (W.carryAlong source.width) nodes
    (qeBooleanStackRawSeed_width source nodes) (qeBooleanStackRoundRoute nodes)

/-- The final stack head is the single result wire. -/
abbrev qeBooleanStackFromNode (source : LayerSchedule) (nodes : ℕ) : LayerSchedule :=
  (qeBooleanStackRaw source nodes).routeInto (bitSource 1) AddressedGate.copy

/-- Build the directory of the backward stack loop and its final head read. -/
theorem qeBooleanStackFromNode_directory {source : List Bool → LayerSchedule} (hS : LayerDirectory
    source)
    {nodes : List Bool → ℕ} (hn : DirectoryNat nodes) :
    LayerDirectory (fun x => qeBooleanStackFromNode (source x) (nodes x)) := by
  let capacity := hn.add (.constant 1)
  let W := qeBooleanStackStepSchedule_directory capacity
  have seed : LayerDirectory (fun x => qeBooleanStackRawSeed (source x) (nodes x)) := by
    apply hS.routeInto (LayerDirectory.source (W.width.add hS.width))
    intro shape layer wire hf _ hi
    let width := W.width.comp hf
    exact .branch (hi.lt width) (.constant false) (.copy (hi.sub width))
  have raw : LayerDirectory (fun x => qeBooleanStackRaw (source x) (nodes x)) := by
    apply (W.carryAlong hS.width).repeated seed hn (fun x => qeBooleanStackRawSeed_width
      (source x) (nodes x))
    intro shape round wire hf hr hi
    let c := DirectoryNat.constant
    let width := W.width.comp hf
    let cap := capacity.comp hf
    let lit := W.literalCount.comp hf
    let node := (((hn.comp hf).sub (c 1)).sub hr).mul (c 4)
    let operand := DirectoryGate.branch (hi.lt cap) (.copy hi)
      (.copy (width.add (node.add (hi.sub cap))))
    exact .branch (hi.lt width) (.branch (hi.lt lit) operand (.constant false))
      (.copy (width.add (hi.sub width)))
  exact raw.routeInto (LayerDirectory.source (.constant 1)) (fun _ _ hi => .copy hi)

/-- The stack loop adds ten layers per instruction and two routing layers. -/
theorem qeBooleanStackFromNode_depth (source : LayerSchedule) (nodes : ℕ) :
    (qeBooleanStackFromNode source nodes).depth = source.depth + 10 * nodes + 2 := by
  change (source.depth + (1 + 0)) + nodes * ((qeBooleanStackStepSchedule (nodes + 1)).depth +
    1) + (1 + 0) = _
  rw [qeBooleanStackStepSchedule_depth, Nat.mul_comm nodes]
  omega

/-- Locate the layer at the start of a specified stack round. -/
abbrev qeBooleanStackBoundary (source : LayerSchedule) (nodes round : ℕ) : ℕ :=
  repeatedScheduleBoundary (qeBooleanStackRawSeed source nodes)
    ((qeBooleanStackStepSchedule (nodes + 1)).carryAlong source.width) round

/-- The stack starts with false at every operand position. -/
theorem qeBooleanStackBoundary_zero (source : LayerSchedule) (nodes : ℕ)
    (input : Fin source.literalCount → Bool) (i : Fin (nodes + 1)) :
    (qeBooleanStackRaw source nodes).contents input (qeBooleanStackBoundary source nodes 0) i.val
      = false := by
  let W := qeBooleanStackStepSchedule (nodes + 1)
  let seed := qeBooleanStackRawSeed source nodes
  have hw : i.val < W.width := i.isLt.trans_le W.resultCount_le
  change (qeBooleanStackRaw source nodes).contents input seed.depth i.val = _
  rw [seed.contents_append_initial _ _ _ _ _ _ (Nat.le_refl seed.depth)]
  change (source.routeInto (bitSource (W.width + source.width)) (qeBooleanStackSeedGate
    W.width)).contents input _ _ = _
  rw [LayerSchedule.routeInto_contents,
    bitSource_contents (i := ⟨i.val, hw.trans_le (Nat.le_add_right _ _)⟩)]
  exact congrArg (AddressedGate.eval (source.contents input source.depth)) (ite_eq_left hw)

/-- A round boundary gives the circuit output for the preceding stack and addressed instruction. -/
theorem qeBooleanStackRaw_round {source : LayerSchedule} {nodes round : ℕ} (hr : round < nodes)
    (input : Fin source.literalCount → Bool) :
    let W := qeBooleanStackStepSchedule (nodes + 1)
    let S := qeBooleanStackRaw source nodes
    let prior := S.contents input (qeBooleanStackBoundary source nodes round)
    let args := fun i : Fin W.literalCount => (qeBooleanStackRoundLoad nodes W.width round
      i.val).eval prior
    let retained := fun i : Fin source.width => prior (W.width + i.val)
    S.contents input (qeBooleanStackBoundary source nodes (round + 1)) =
      (W.carryAlong source.width).contents (W.carryInputs args retained) W.depth := by
  intro W S prior args retained
  have hs := repeatedSchedule_next (seed := qeBooleanStackRawSeed source nodes)
    (s := W.carryAlong source.width) hr (qeBooleanStackRawSeed_width source nodes)
    (qeBooleanStackRoundRoute nodes) input
  refine hs.trans ?_
  congr 1
  funext wire
  exact W.carryRoute_eval (qeBooleanStackRoundLoad nodes W.width round)
    (fun k => .copy (W.width + k)) prior wire

/-- The complete input bank is unchanged at every transition boundary. -/
theorem qeBooleanStackRaw_metadata {source : LayerSchedule} {nodes : ℕ}
    (input : Fin source.literalCount → Bool) (round : ℕ) (hr : round ≤ nodes) (i : ℕ) :
    let W := qeBooleanStackStepSchedule (nodes + 1)
    let S := qeBooleanStackRaw source nodes
    S.contents input (qeBooleanStackBoundary source nodes round) (W.width + i) =
      source.contents input source.depth i := by
  intro W S
  by_cases hi : i < source.width
  · induction round with
    | zero =>
      let seed := qeBooleanStackRawSeed source nodes
      change S.contents input seed.depth (W.width + i) = _
      rw [seed.contents_append_initial _ _ _ _ _ _ (Nat.le_refl seed.depth)]
      change (source.routeInto (bitSource (W.width + source.width)) (qeBooleanStackSeedGate
        W.width)).contents
        input _ (W.width + i) = _
      rw [LayerSchedule.routeInto_contents,
        bitSource_contents (i := ⟨W.width + i, Nat.add_lt_add_left hi _⟩)]
      simp only [qeBooleanStackSeedGate, Nat.not_lt.mpr (Nat.le_add_right W.width i), ite_false,
        Nat.add_sub_cancel_left, AddressedGate.eval]
    | succ r ih =>
      rw [qeBooleanStackRaw_round (Nat.lt_of_succ_le hr) input]
      exact (W.carryAlong_retained _ _ le_rfl ⟨i, hi⟩).trans (ih (Nat.le_of_succ_le hr))
  · have hWidth : S.width = W.width + source.width := qeBooleanStackRawSeed_width source nodes
    have hOut : ¬ W.width + i < S.width := by rw [hWidth]; omega
    exact (contents_zero_outside S input _ _ hOut).trans (contents_zero_outside source input
      _ _ hi).symm

end RelativizedClasses
