import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.GateFlags

/-! # Invoke the original directory only on the compact valid address packet -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace PaddedGateMachines

variable {family : List Bool → LayerSchedule}

/-- The original query uses the unchanged shape and low digits bounded by the old width. -/
def compactPacket (shape : List Bool) (layer wire : ℕ) : List Bool :=
  pair shape (true :: pair layer.bits (lowWord (family := family) shape wire))

private theorem outsideAddressPair (m : PaddedGateMachines family) (i : Fin m.count)
    (n1 : i ≠ m.live 1) (n6 : i ≠ m.live 6) (n9 : i ≠ m.live 9) :
    i ∉ Set.range m.addressPair := by
  rintro ⟨j, eq⟩
  fin_cases j
  · exact n1 eq.symm
  · exact n6 eq.symm
  · exact n9 eq.symm

private theorem outsideDataPair (m : PaddedGateMachines family) (i : Fin m.count)
    (n0 : i ≠ m.live 0) (n5 : i ≠ m.live 5) (n10 : i ≠ m.live 10) :
    i ∉ Set.range m.dataPair := by
  rintro ⟨j, eq⟩
  fin_cases j
  · exact n0 eq.symm
  · exact n5 eq.symm
  · exact n10 eq.symm

private theorem originalAfterLive (m : PaddedGateMachines family)
    (i : Fin (m.original.workCount + 2)) (j : Fin 12) :
    m.originalSlots i ≠ m.live j := by
  intro eq
  have value := congrArg Fin.val eq
  change m.originalStart + i.val = 0 + j.val at value
  have precedes := j.isLt
  unfold originalStart at value
  omega

/-- The original compact transducer writes exactly its own decoded answer. -/
theorem compactBranch_between (m : PaddedGateMachines family) (shape : List Bool) (layer wire : ℕ)
    {inputLength cap : ℕ} (first : MachineTapes m.count)
    (ready : RegisterFrameReady first inputLength cap) (offer : m.CompactReady first shape
      layer wire)
    (room : (compactPacket (family := family) shape layer wire).length + 2 ≤ cap)
    (time : 1 + m.original.timeBound.eval (compactPacket (family := family) shape layer wire).length
      ≤ cap) :
    ∃ finish, WorkspaceBetween m.compactBranch first finish inputLength (4 * cap + 5) ∧
      finish.Parked ∧ finish.output.HasOutput
        (parallelDirectoryAnswer (fun w => (family w).circuit) (compactPacket (family :=
          family) shape layer wire)) := by
  let low := lowWord (family := family) shape wire
  let address := pair layer.bits low
  let payload := true :: address
  let packet := compactPacket (family := family) shape layer wire
  have roomPacket : packet.length + 2 ≤ cap := room
  have timePacket : 1 + m.original.timeBound.eval packet.length ≤ cap := time
  have totalLen : packet.length = 2 * shape.length + 2 + (address.length + 1) := by
    simp only [packet, compactPacket, address, low, pair_length, List.length_cons]
  have addressLen : address.length = 2 * layer.bits.length + 2 + low.length := pair_length _ _
  have firstRoom : pairInputWorkTime layer.bits low + 1 ≤ cap := by
    unfold pairInputWorkTime
    omega
  obtain ⟨paired, pairRun, pairedParked, pairedMarkers, pairedFit, pairedInput,
    pairedOutput, addressCode, kept⟩ :=
      pairParkedRegisters_run m.addressPair first layer.bits low inputLength cap ready.parked
        ready.markers ready.fits ready.inputHead ready.outputBlank offer.layerWord offer.wireWord
        (offer.requestBlank 9 (by decide)) firstRoom
  have pairedReady : RegisterFrameReady paired inputLength cap :=
    ⟨pairedParked, pairedMarkers, pairedFit, pairedInput.symm ▸ ready.inputHead, pairedOutput⟩
  have stable1 (j : Fin 12) (n1 : j ≠ 1) (n6 : j ≠ 6) (n9 : j ≠ 9) :
      paired.work (m.live j) = first.work (m.live j) :=
    kept _ (outsideAddressPair m _ (m.live_ne n1) (m.live_ne n6) (m.live_ne n9))
  let tagged := paired.setWork (m.live 5) (registerWord payload)
  have one : paired.work (m.live 5) = registerWord [true] :=
    (stable1 5 (by decide) (by decide) (by decide)).trans offer.one
  obtain ⟨tagRun, taggedReady⟩ := prependRegisterBit_between (m.live 9) (m.live 5)
    (m.live_ne (by decide)) paired pairedReady true address addressCode one (by omega)
  have stable2 (j : Fin 12) (n1 : j ≠ 1) (n5 : j ≠ 5) (n6 : j ≠ 6) (n9 : j ≠ 9) :
      tagged.work (m.live j) = first.work (m.live j) :=
    (MachineTapes.setWork_elsewhere _ (m.live_ne n5) _).trans (stable1 j n1 n6 n9)
  have nextRoom : pairInputWorkTime shape payload + 1 ≤ cap := by
    unfold pairInputWorkTime
    simp only [payload, List.length_cons]
    omega
  obtain ⟨assembled, packetRun, assemParked, assemMarkers, assemFit, assemInput,
    assemOutput, packetCode, untouched⟩ :=
      pairParkedRegisters_run m.dataPair tagged shape payload inputLength cap taggedReady.parked
        taggedReady.markers taggedReady.fits taggedReady.inputHead taggedReady.outputBlank
        ((stable2 0 (by decide) (by decide) (by decide) (by decide)).trans offer.shapeWord)
        (MachineTapes.setWork_at _ _ _)
        ((stable2 10 (by decide) (by decide) (by decide) (by decide)).trans (offer.requestBlank 10
          (by decide)))
        nextRoom
  have assembledReady : RegisterFrameReady assembled inputLength cap :=
    ⟨assemParked, assemMarkers, assemFit, assemInput.symm ▸ taggedReady.inputHead, assemOutput⟩
  have scratch (i : Fin (m.original.workCount + 2)) : assembled.work (m.originalSlots i)
    = parkedBlank := by
    have apart (j : Fin 12) := originalAfterLive m i j
    exact (untouched _ (outsideDataPair m _ (apart 0) (apart 5) (apart 10))).trans
      ((MachineTapes.setWork_elsewhere _ (apart 5) _).trans
        ((kept _ (outsideAddressPair m _ (apart 1) (apart 6) (apart 9))).trans
          (offer.privateBlank i)))
  have late (j : Fin 12) : m.live j ∉ Set.range m.originalSlots :=
    fun ⟨i, eq⟩ => originalAfterLive m i j eq
  have outputFree : assembled.work (m.live 11) = parkedBlank :=
    (untouched _ (outsideDataPair m _ (m.live_ne (by decide)) (m.live_ne (by decide))
      (m.live_ne (by decide)))).trans
      ((stable2 11 (by decide) (by decide) (by decide) (by decide)).trans (offer.requestBlank 11
        (by decide)))
  obtain ⟨answer, write, answerReady, _, code, _⟩ :=
    writeShortField_between m.original (m.live 10) (m.live 11) m.originalSlots
      (late 10) (late 11) assembled assembledReady packet packetCode scratch outputFree
        (by omega) timePacket
  let result := parallelDirectoryAnswer (fun w => (family w).circuit) packet
  have outputFit : result.length ≤ cap := by
    have bound := m.original.computes.output_length_le packet
    exact bound.trans (by omega)
  obtain ⟨finish, emit, parked, output⟩ :=
    emitRegisterCode_between answer answerReady [] result (m.live 11) code (by omega)
  have prepared : RegisterProgramRun inputLength (4 * cap + 5)
      [pairParkedRegistersTM m.addressPair, prependRegisterBitTM (m.live 9) (m.live 5),
        pairParkedRegistersTM m.dataPair,
        writeShortFieldTM m.original (m.live 10) (m.live 11) m.originalSlots] first answer :=
    .next ready.markers pairedReady.parked (pairRun.mono (by omega))
      (.next pairedReady.markers taggedReady.parked (tagRun.mono (by omega))
        (.next taggedReady.markers assembledReady.parked (packetRun.mono (by omega))
          (.next assembledReady.markers answerReady.parked write (.nil (answerReady.mono
            (by omega))))))
  have program := (prepared.workspace (by omega)).seq_parked (by omega) (ready.markers.cfg _)
    answerReady.parked (emit.mono (by rw [List.length_nil]; omega))
  exact ⟨finish, program, parked, by simpa only [List.nil_append] using output⟩

end PaddedGateMachines

end RelativizedClasses
