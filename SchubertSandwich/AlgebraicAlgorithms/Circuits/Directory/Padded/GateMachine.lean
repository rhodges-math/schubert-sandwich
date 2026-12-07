import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.GateCompact

/-! # Answer widened queries using the explicit range dispatcher -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace PaddedGateMachines

variable {family : List Bool → LayerSchedule}

/-- The compact packet decodes to the old circuit's original gate code. -/
theorem compactAnswer (shape : List Bool) (layer : Fin (family shape).depth) (wire : ℕ)
    (inside : wire < (family shape).width) :
    parallelDirectoryAnswer (fun w => (family w).circuit)
      (compactPacket (family := family) shape layer.val wire) =
      ((family shape).circuit.gate layer ⟨wire, inside⟩).code := by
  have live : layer.val < (family shape).depth ∧ wire < (family shape).width :=
    ⟨layer.isLt, inside⟩
  simp only [compactPacket, parallelDirectoryAnswer, pairFst_pair, pairSnd_pair, directoryAnswerFor,
    Nat.fromBitsLE_bits, lowWord_value (family := family) inside, dite_eq_left live]
  rw [pairFst_pair]

/-- The real range controller answers every widened query with its exact padded instruction. -/
theorem between (m : PaddedGateMachines family) (power : ℕ) (shape : List Bool)
    (layer : Fin (directoryPaddedSchedule family power shape).depth)
    (wire : Fin (directoryPaddedSchedule family power shape).width)
    {inputLength cap : ℕ} (first : MachineTapes m.count)
    (ready : RegisterFrameReady first inputLength cap) (start : m.Start first shape layer.val
      wire.val)
    (wireRoom : wire.val.bits.length + 2 ≤ cap) (cutRoom : (family shape).width.size + 2 ≤ cap)
    (highTime : 1 + m.flag.timeBound.eval (highWord (family := family) shape wire.val).length ≤ cap)
    (lowTime : 1 + m.flag.timeBound.eval (family shape).width.size ≤ cap)
    (compactRoom : (compactPacket (family := family) shape layer.val wire.val).length + 2 ≤ cap)
    (compactTime : 1 + m.original.timeBound.eval
      (compactPacket (family := family) shape layer.val wire.val).length ≤ cap) :
    ∃ finish, WorkspaceBetween m.machine first finish inputLength (4 * cap + 7) ∧
      finish.Parked ∧ finish.output.HasOutput
        ((directoryPaddedSchedule family power shape).circuit.gate layer wire).code := by
  let high := highFlag (family := family) shape wire.val
  let low := lowFlag (family := family) shape wire.val
  obtain ⟨checked, scan, checkedReady, flagHigh, flagLow, stable⟩ :=
    m.flags_between shape layer.val wire.val first ready start wireRoom cutRoom highTime lowTime
  let phase := advanceTagFrame checked m.highTag 1
  let entry := advanceTagFrame phase m.lowTag 1
  have distinct : m.highTag ≠ m.lowTag := fun eq =>
    (by decide : (2 : Fin 4) ≠ 3) ((lastFlagPairLive m.flag).injective (m.flagSlots.injective eq))
  have lowHere : phase.work m.lowTag = registerWord [low] :=
    (MachineTapes.setWork_elsewhere _ distinct.symm _).trans flagLow
  have phaseReady := checkedReady.advanceOne m.highTag high flagHigh (by omega)
  have entryReady := phaseReady.advanceOne m.lowTag low lowHere (by omega)
  have preserved (i : Fin m.count) (outside : i ∉ Set.range m.flagSlots) :
      entry.work i = (m.afterCompare first shape wire.val).work i :=
    (MachineTapes.setWork_elsewhere _ (fun eq => outside ⟨_, eq.symm⟩) _).trans
      ((MachineTapes.setWork_elsewhere _ (fun eq => outside ⟨_, eq.symm⟩) _).trans
        (stable i outside))
  have retained (i : Fin 12) (n6 : i ≠ 6) (n7 : i ≠ 7) (n8 : i ≠ 8) :
      entry.work (m.live i) = first.work (m.live i) :=
    (preserved _ (m.flagOutside_live i n7 n8)).trans
      (m.afterCompare_work_elsewhere shape wire.val first _ (m.live_ne n6) (m.live_ne n7)
        (m.live_ne n8))
  have lowCode : entry.work (m.live 6) = registerWord (lowWord (family := family) shape wire.val) :=
    (preserved _ (m.flagOutside_live 6 (by decide) (by decide))).trans
      ((MachineTapes.setWork_elsewhere _ (m.live_ne (by decide : (6 : Fin 12) ≠ 8)) _).trans
        ((MachineTapes.setWork_elsewhere _ (m.live_ne (by decide : (6 : Fin 12) ≠ 7)) _).trans
          (MachineTapes.setWork_at _ _ _)))
  have offer : m.CompactReady entry shape layer.val wire.val := by
    refine ⟨(retained 0 (by decide) (by decide) (by decide)).trans (start.stored 0),
      (retained 1 (by decide) (by decide) (by decide)).trans (start.stored 1), lowCode,
      (retained 5 (by decide) (by decide) (by decide)).trans (start.stored 5), ?_, ?_⟩
    · intro i after
      have apart (j : Fin 12) (before : j.val < 9) : i ≠ j := by
        intro eq
        have value := congrArg Fin.val eq
        omega
      exact (retained i (apart 6 (by decide)) (apart 7 (by decide)) (apart 8 (by decide))).trans
        (start.blank _ (by change 6 ≤ 0 + i.val; omega))
    · intro j
      let tape := m.originalSlots j
      have location : tape.val = m.originalStart + j.val := rfl
      have noFlag : tape ∉ Set.range m.flagSlots := by
        rintro ⟨i, equal⟩
        have low := m.flagBeforeOriginal i
        rw [equal, location] at low
        omega
      have apart (i : Fin 12) : tape ≠ m.live i := by
        intro eq
        have value := congrArg Fin.val eq
        change m.originalStart + j.val = 0 + i.val at value
        have before := i.isLt
        unfold originalStart at value
        omega
      exact (preserved _ noFlag).trans
        ((m.afterCompare_work_elsewhere shape wire.val first _ (apart 6) (apart 7) (apart 8)).trans
          (start.blank _ (by rw [location]; unfold originalStart; omega)))
  have answer : ∃ finish, WorkspaceBetween (m.branch high low) entry finish inputLength
    (4 * cap + 5) ∧
      finish.Parked ∧ finish.output.HasOutput
        ((directoryPaddedSchedule family power shape).circuit.gate layer wire).code := by
    by_cases valid : wire.val < (family shape).width
    · have guard : (!high && low) = true := (rangeAccept_iff (family := family) shape
        wire.val).mpr valid
      obtain ⟨finish, use, parked, code⟩ :=
        m.compactBranch_between shape layer.val wire.val entry entryReady offer compactRoom
          compactTime
      have result : finish.output.HasOutput
          ((directoryPaddedSchedule family power shape).circuit.gate layer wire).code := by
        rw [directoryPaddedGate_inRange family power shape layer wire valid]
        rwa [compactAnswer (family := family) shape layer wire.val valid] at code
      refine ⟨finish, ?_, parked, result⟩
      rw [branch, ite_eq_left guard]
      exact use
    · have guard : ¬ ((!high && low) = true) := fun h =>
        valid ((rangeAccept_iff (family := family) shape wire.val).mp h)
      have free : entry.output.HasBinaryPrefix [] := by
        rw [entryReady.outputBlank]
        exact binaryWordCursor_prefix []
      have fits : (entry.atState ()).WithinDecisionSpace inputLength cap :=
        entry.within _ entryReady.fits entryReady.inputHead (by rw [entryReady.outputBlank]; rfl)
      obtain ⟨finish, use, parked, _, _, output⟩ :=
        emitOutputPrefix_between [false, false, false] entry entryReady.parked entryReady.markers
          fits (by omega) [] free
      have result : finish.output.HasOutput
          ((directoryPaddedSchedule family power shape).circuit.gate layer wire).code := by
        rw [directoryPaddedGate_outside family power shape layer wire valid]
        exact output.hasOutput
      refine ⟨finish, ?_, parked, result⟩
      rw [branch, ite_eq_right guard]
      exact use.mono (by
        rw [show ([false, false, false] : List Bool).length = 3 from rfl]
        omega)
  obtain ⟨finish, branchRun, parked, output⟩ := answer
  have dispatch := registerFlagPair_between m.highTag m.lowTag distinct m.branch checked finish
    high low checkedReady flagHigh flagLow (by omega) (by omega) parked branchRun
  exact ⟨finish, WorkspaceBetween.seq_parked (by omega) (ready.markers.cfg _) checkedReady.parked
    (scan.mono (by omega)) dispatch, parked, output⟩

end PaddedGateMachines

end RelativizedClasses
