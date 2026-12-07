import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.IndexedReadoutCallbacks
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutRoundMachine
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.ParkedTagSelection
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutCanonicalReply

/-! # Running exactly the callback selected by a tagged readout request -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace IndexedReadoutMachines

private theorem consume_other {n : ℕ} (first : MachineTapes n) {i tag : Fin n}
    (other : i ≠ tag) : (first.consumeTag tag).work i = first.work i :=
  MachineTapes.setWork_elsewhere _ other _

private theorem after_seam_keeps {n : ℕ} {tapes : MachineTapes n} (i : Fin n)
    (parked : Parked (tapes.work i)) :
    tapes.advanceMarkers.work i = tapes.work i :=
  transitionTape_eq_self parked.read_ne_start

private theorem after_seam_output {n : ℕ} {tapes : MachineTapes n}
    (blank : tapes.output = parkedBlank) : tapes.advanceMarkers.output = parkedBlank := by
  change transitionTape tapes.output = parkedBlank
  rw [blank]
  exact transitionTape_eq_self (t := parkedBlank) (registerWord_parked []).read_ne_start

/-- Execute the compact action encoded in the two tag bits and the payload tape. -/
theorem readReply_run (m : IndexedReadoutMachines) (first : MachineTapes m.count)
    (word answer : List Bool) (action : ReadoutAction) (capacity : ℕ)
    (large : 3 ≤ capacity) (parked : first.Parked) (markers : first.Markers)
    (fits : first.RegistersFit capacity) (realInput : first.input = registerWord word)
    (out : first.output = parkedBlank)
    (tag : first.work m.tagSlot = registerWord (action.code.take 2))
    (payload : first.work m.payloadSlot = registerWord (action.code.drop 2))
    (reply : first.work m.replySlot = parkedBlank)
    (tagOutsideDescriptor : m.tagSlot ∉ Set.range m.descriptorSlots)
    (desc : m.descriptor.qstart ≠ m.descriptor.qhalt)
    (descriptorReady : ∀ packet, action = .descriptor packet → ∀ i,
      first.work (m.descriptorSlots i) = m.descriptor.applyPre packet first.input i)
    (answered : action.AnsweredWithin m.descriptor word capacity answer) :
    ∃ last, WorkspaceBetween m.readReply first last word.length (capacity + 2) ∧
      last.Parked ∧ last.Markers ∧ last.RegistersFit capacity ∧
      last.input = first.input ∧ last.output = parkedBlank ∧
      (last.work m.replySlot).HasOutput answer ∧
      ∀ i, i ≠ m.tagSlot → i ∉ Set.range m.descriptorSlots → i ∉ Set.range m.literalSlots →
        last.work i = first.work i := by
  let once := first.consumeTag m.tagSlot
  let twice := once.consumeTag m.tagSlot
  let inner := workTagTM m.tagSlot m.descriptorMachine m.literalMachine
  have headAt (i : Fin m.count) (other : i ≠ m.tagSlot) :
      twice.work i = first.work i :=
    (consume_other once other).trans (consume_other first other)
  have firstHead : (first.work m.tagSlot).head = 1 := by rw [tag]; rfl
  have onceHead : (once.work m.tagSlot).head = 2 := by
    change ((first.setWork m.tagSlot ((first.work m.tagSlot).move .right)).work m.tagSlot).head = 2
    rw [MachineTapes.setWork_at]
    change (first.work m.tagSlot).head + 1 = 2
    omega
  have onceParked := MachineTapes.consumeTag_parked parked m.tagSlot
  have onceMarkers := MachineTapes.consumeTag_markers markers m.tagSlot
  have onceFit := MachineTapes.consumeTag_fits fits (tag := m.tagSlot) (by omega)
  have twiceParked := MachineTapes.consumeTag_parked onceParked m.tagSlot
  have twiceMarkers := MachineTapes.consumeTag_markers onceMarkers m.tagSlot
  have twiceFit := MachineTapes.consumeTag_fits onceFit (tag := m.tagSlot) (by
    change (once.work m.tagSlot).head < capacity
    rw [onceHead]
    omega)
  have firstBound : first.input.head ≤ word.length + 1 := by rw [realInput]; change 1 ≤ _; omega
  have outOne : first.output.head = 1 := by rw [out]; rfl
  have firstWithin := MachineTapes.within (tapes := first) m.readReply.qstart fits firstBound outOne
  have onceWithin := MachineTapes.within (tapes := once) inner.qstart onceFit firstBound outOne
  have payloadNe : m.payloadSlot ≠ m.tagSlot := by
    intro h
    have q := congrArg Fin.val h
    change 3 = 2 at q
    contradiction
  have replyNe : m.replySlot ≠ m.tagSlot := by
    intro h
    have q := congrArg Fin.val h
    change 4 = 2 at q
    contradiction
  have onceRead : (once.work m.tagSlot).read = (first.work m.tagSlot).cells 2 := by
    change ((first.setWork m.tagSlot ((first.work m.tagSlot).move .right)).work m.tagSlot).read = _
    rw [MachineTapes.setWork_at]
    change (first.work m.tagSlot).cells ((first.work m.tagSlot).head + 1) = _
    rw [firstHead]
  cases action with
  | returned value => exact False.elim answered
  | internal =>
    have response : answer = [] := answered
    have firstBit : (first.work m.tagSlot).read = Γ.one := by rw [tag]; rfl
    have skipped := parkedSkip_between once onceParked
      (MachineTapes.within (tapes := once) skipTM.qstart onceFit firstBound outOne)
    have selected := WorkspaceBetween.tag_one_parked m.tagSlot skipTM inner first once
      parked onceParked markers firstWithin firstBit skipped
    refine ⟨once, selected.mono (by omega), onceParked, onceMarkers, onceFit, rfl, out, ?_, ?_⟩
    · rw [consume_other first replyNe, reply, response]
      exact registerWord_output []
    · exact fun i other _ _ => consume_other first other
  | descriptor packet =>
    obtain ⟨space, small, writes⟩ := answered
    have firstBit : (first.work m.tagSlot).read ≠ Γ.one := by
      rw [tag]
      exact (by decide : Γ.zero ≠ Γ.one)
    have secondBit : (once.work m.tagSlot).read = Γ.one := by rw [onceRead, tag]; rfl
    have positioned : ∀ i, twice.work (m.descriptorSlots i) =
        m.descriptor.applyPre packet twice.input i := by
      intro i
      have different : m.descriptorSlots i ≠ m.tagSlot :=
        fun eq => tagOutsideDescriptor (eq ▸ Set.mem_range_self i)
      rw [headAt _ different]
      exact descriptorReady packet rfl i
    obtain ⟨after, ran, hinput, houtput, response, retained⟩ :=
      descriptorReply_run m.descriptor m.descriptorSlots desc twice packet answer
        space word.length capacity writes small twiceParked twiceMarkers twiceFit firstBound
        out positioned
    have selected := WorkspaceBetween.tag_one m.tagSlot m.descriptorMachine m.literalMachine
      once after word.length capacity onceMarkers.2.1 onceWithin secondBit (by
        rw [consumeTag_eq onceParked]
        exact ran)
    have afterMarkers := ran.markers twiceMarkers
    let final := after.advanceMarkers
    have finalParked := afterMarkers.parked_after_seam
    have outer := WorkspaceBetween.tag_zero_parked m.tagSlot skipTM inner first final parked
      finalParked markers (decisionWindow_mono firstWithin (Nat.le_succ _)) firstBit selected
    refine ⟨final, outer, finalParked, afterMarkers.after_seam,
      (ran.registersFit twiceFit).after_seam (by omega) afterMarkers, ?_,
      after_seam_output houtput, ?_, ?_⟩
    · change transitionInput after.input = first.input
      rw [hinput]
      exact transitionInput_eq_self parked.1.read_ne_start
    · change (transitionTape (after.work m.replySlot)).HasOutput answer
      apply (Tape.hasOutput_congr (transitionTape_cells _ (afterMarkers.2.1 _).2) _).mpr
      have resultSlot : m.descriptorSlots (Fin.last (m.descriptorTapes + 1)) = m.replySlot := by
        unfold descriptorSlots
        exact registerSlots_result ..
      rw [resultSlot] at response
      exact response
    · intro i other offD _
      have keep := (retained i offD).trans (headAt i other)
      change transitionTape (after.work i) = _
      rw [keep, transitionTape_eq_self (parked.2.1 i).read_ne_start]
  | literal address =>
    obtain ⟨within, small, value⟩ := answered
    have firstBit : (first.work m.tagSlot).read ≠ Γ.one := by
      rw [tag]
      exact (by decide : Γ.zero ≠ Γ.one)
    have secondBit : (once.work m.tagSlot).read ≠ Γ.one := by
      rw [onceRead, tag]
      exact (by decide : Γ.zero ≠ Γ.one)
    have positioned : twice.work (m.literalSlots 0) = registerWord address := by
      change twice.work m.payloadSlot = registerWord address
      rw [headAt _ payloadNe, payload]
      rfl
    have empty : twice.work (m.literalSlots 1) = parkedBlank := by
      change twice.work m.replySlot = parkedBlank
      rw [headAt _ replyNe, reply]
    obtain ⟨after, ran, hinput, houtput, response, retained⟩ :=
      literalReply_run m.literalSlots twice word address capacity within small twiceParked
        twiceFit realInput out positioned empty
    have selected := WorkspaceBetween.tag_zero m.tagSlot m.descriptorMachine m.literalMachine
      once after word.length capacity onceMarkers.2.1 onceWithin secondBit (by
        rw [consumeTag_eq onceParked]
        exact ran)
    have afterMarkers := ran.markers twiceMarkers
    let final := after.advanceMarkers
    have finalParked := afterMarkers.parked_after_seam
    have outer := WorkspaceBetween.tag_zero_parked m.tagSlot skipTM inner first final parked
      finalParked markers (decisionWindow_mono firstWithin (Nat.le_succ _)) firstBit selected
    refine ⟨final, outer, finalParked, afterMarkers.after_seam,
      (ran.registersFit twiceFit).after_seam (by omega) afterMarkers, ?_,
      after_seam_output houtput, ?_, ?_⟩
    · change transitionInput after.input = first.input
      rw [hinput]
      exact transitionInput_eq_self parked.1.read_ne_start
    · change (transitionTape (after.work m.replySlot)).HasOutput answer
      apply (Tape.hasOutput_congr (transitionTape_cells _ (afterMarkers.2.1 _).2) _).mpr
      rw [value]
      exact response
    · intro i other _ offL
      have keep := (retained i offL).trans (headAt i other)
      change transitionTape (after.work i) = _
      rw [keep, transitionTape_eq_self (parked.2.1 i).read_ne_start]

end IndexedReadoutMachines

end RelativizedClasses
