import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.BroadcastFamily

/-! # Two independent computations on the same literals with consecutive output words -/

namespace RelativizedClasses

open Complexity

private abbrev pairSharedWidth (a b : LayerSchedule) : ℕ := max a.width b.width
private abbrev pairSharedDepth (a b : LayerSchedule) : ℕ := max a.depth b.depth

private abbrev pairPad (s : LayerSchedule) (width depth : ℕ)
    (hw : s.width ≤ width) : LayerSchedule :=
  (s.holdResults (depth - s.depth)).zeroExtend width hw

private abbrev leftPairArm (a b : LayerSchedule) : LayerSchedule :=
  pairPad a (pairSharedWidth a b) (pairSharedDepth a b) (le_max_left _ _)

private abbrev rightPairArm (a b : LayerSchedule) : LayerSchedule :=
  pairPad b (pairSharedWidth a b) (pairSharedDepth a b) (le_max_right _ _)

/-- Both arms run in their independent padded registers. -/
abbrev parallelPairBank (a b : LayerSchedule) : LayerSchedule :=
  broadcastFamily (fun k => if k = 0 then leftPairArm a b else rightPairArm a b) 2

/-- Extract the leading results from the two independent blocks. -/
def parallelPairGather (a b : LayerSchedule) (wire : ℕ) : AddressedGate :=
  if wire < a.resultCount then .copy wire
  else .copy (pairSharedWidth a b + (wire - a.resultCount))

/-- Run both schedules on one common input prefix and concatenate their result prefixes. -/
abbrev LayerSchedule.parallelPair (a b : LayerSchedule) : LayerSchedule :=
  (parallelPairBank a b).routeInto (bitSource (a.resultCount + b.resultCount))
    (parallelPairGather a b)

private theorem pairPad_final {s : LayerSchedule} {width depth : ℕ}
    (hw : s.width ≤ width) (hd : s.depth ≤ depth)
    (input : Fin s.literalCount → Bool) (i : Fin s.resultCount) :
    (pairPad s width depth hw).contents input depth i.val = s.contents input s.depth i.val := by
  rw [LayerSchedule.contents_zeroExtend]
  have eq := s.contents_holdResults (depth - s.depth) input i (depth - s.depth) le_rfl
  rwa [Nat.add_sub_of_le hd] at eq

private theorem parallelPairBank_read {a b : LayerSchedule} (h : b.literalCount = a.literalCount)
    (input : Fin a.literalCount → Bool) (slot : Fin 2) (bit : Fin (pairSharedWidth a b)) :
    let A := parallelPairBank a b
    let side := if slot.val = 0 then leftPairArm a b else rightPairArm a b
    A.contents input A.depth (slot.val * pairSharedWidth a b + bit.val) =
      side.contents (fun j => input (j.cast (by
        change (if slot.val = 0 then leftPairArm a b else rightPairArm a b).literalCount
          = a.literalCount
        split
        · rfl
        · exact h))) (pairSharedDepth a b) bit.val := by
  intro A side
  let family := fun k => if k = 0 then leftPairArm a b else rightPairArm a b
  have hW (j : Fin 2) : (family j.val).width = (family 0).width := by simp [family]; split <;> rfl
  have hL (j : Fin 2) : (family j.val).literalCount = (family 0).literalCount := by
    simp only [family, ite_true]
    split
    · rfl
    · exact h
  have hD (j : Fin 2) : (family j.val).depth = (family 0).depth := by
    change (family j.val).depth = (leftPairArm a b).depth
    have ha : a.depth + (pairSharedDepth a b - a.depth) = pairSharedDepth a b := Nat.add_sub_of_le
      (le_max_left _ _)
    have hb : b.depth + (pairSharedDepth a b - b.depth) = pairSharedDepth a b := Nat.add_sub_of_le
      (le_max_right _ _)
    unfold family
    split
    · rfl
    · exact hb.trans ha.symm
  have run := broadcastFamily_contents (family := family) (blocks := 2) hL hW hD input slot bit
  have he : (family 0).depth = pairSharedDepth a b := Nat.add_sub_of_le (le_max_left _ _)
  exact run.trans (congrArg (fun depth => side.contents _ depth bit.val) he)

/-- Each first-arm output has the ordinary evaluation of the first schedule. -/
theorem LayerSchedule.parallelPair_left {a b : LayerSchedule} (h : b.literalCount = a.literalCount)
    (input : Fin a.literalCount → Bool) (i : Fin a.resultCount) :
    (a.parallelPair b).circuit.eval input (i.castLE (Nat.le_add_right _ _)) = a.circuit.eval
      input i := by
  let j := i.castLE (a.resultCount_le.trans (le_max_left a.width b.width))
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (parallelPairGather a b i.val).eval _ = _
  rw [parallelPairGather, ite_eq_left i.isLt, AddressedGate.eval]
  have run := parallelPairBank_read h input (0 : Fin 2) j
  change (parallelPairBank a b).contents input (parallelPairBank a b).depth (0 * pairSharedWidth
    a b + i.val) =
    (leftPairArm a b).contents input (pairSharedDepth a b) i.val at run
  rw [zero_mul, zero_add] at run
  exact run.trans ((pairPad_final _ (le_max_left _ _) input i).trans (a.eval_eq_contents
    input i).symm)

/-- Every second-arm output is the evaluated second result, with the same input word. -/
theorem LayerSchedule.parallelPair_right {a b : LayerSchedule} (h : b.literalCount = a.literalCount)
    (input : Fin a.literalCount → Bool) (i : Fin b.resultCount) :
    (a.parallelPair b).circuit.eval input
      ⟨a.resultCount + i.val, Nat.add_lt_add_left i.isLt a.resultCount⟩ =
      b.circuit.eval (input ∘ Fin.cast h) i := by
  let j := i.castLE (b.resultCount_le.trans (le_max_right a.width b.width))
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (parallelPairGather a b (a.resultCount + i.val)).eval _ = _
  rw [parallelPairGather, ite_eq_right (by omega : ¬ a.resultCount + i.val < a.resultCount),
    AddressedGate.eval, Nat.add_sub_cancel_left]
  have run := parallelPairBank_read h input (1 : Fin 2) j
  change (parallelPairBank a b).contents input (parallelPairBank a b).depth (1 * pairSharedWidth
    a b + i.val) =
    (rightPairArm a b).contents (input ∘ Fin.cast h) (pairSharedDepth a b) i.val at run
  rw [one_mul] at run
  exact run.trans ((pairPad_final _ (le_max_right _ _) (input ∘ Fin.cast h) i).trans
    (b.eval_eq_contents (input ∘ Fin.cast h) i).symm)


/-- Independent padded schedules retain a compact combined instruction descriptor. -/
theorem LayerDirectory.parallelPair {a b : List Bool → LayerSchedule}
    (ha : LayerDirectory a) (hb : LayerDirectory b) :
    LayerDirectory (fun x => (a x).parallelPair (b x)) := by
  let width := ha.width.max hb.width
  let depth := ha.depth.max hb.depth
  let left := (ha.holdResults (depth.sub ha.depth)).zeroExtend width (fun _ => le_max_left _ _)
  let right := (hb.holdResults (depth.sub hb.depth)).zeroExtend width (fun _ => le_max_right _ _)
  have bank : LayerDirectory (fun x => parallelPairBank (a x) (b x)) := by
    refine broadcastFamilyDirectory (family := fun x i =>
      if i = 0 then leftPairArm (a x) (b x) else rightPairArm (a x) (b x))
      (DirectoryNat.constant 2) left ?_
    intro shape block layer wire hs hblock hl hw
    have branch := DirectoryGate.branch (hblock.eq (DirectoryNat.constant 0))
      (left.router hs hl hw) (right.router hs hl hw)
    apply branch.equal
    intro s
    by_cases h : block s = 0 <;> simp [h]
  apply bank.routeInto (LayerDirectory.source (ha.resultCount.add hb.resultCount))
  intro shape layer wire hs _ hw
  let L := ha.resultCount.comp hs
  exact .branch (hw.lt L) (.copy hw) (.copy ((width.comp hs).add (hw.sub L)))

end RelativizedClasses
