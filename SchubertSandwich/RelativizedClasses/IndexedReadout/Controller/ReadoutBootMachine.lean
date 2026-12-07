import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutBootLayout

/-! # A workspace-bounded start to indexed circuit evaluation -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A short polynomial-time callback uses no more space than its time bound. -/
theorem RegisterTransform.transcribesWithin {f : List Bool → List Bool}
    (operation : RegisterTransform f) (word : List Bool) :
    TranscribesWithin operation.machine word (f word) (operation.timeBound.eval word.length) := by
  let machine := operation.machine
  obtain ⟨finish, duration, durationBound, trace, stop, result⟩ := operation.computes word
  refine ⟨?_, finish, TM.reaches_of_reachesIn trace, stop, result⟩
  intro cfg reached
  obtain ⟨steps, timed⟩ := machine.reaches_to_reachesIn reached
  have beforeHalt : steps ≤ operation.timeBound.eval word.length :=
    (machine.reachesIn_le_halt timed trace stop).trans durationBound
  obtain ⟨input, output, work⟩ := head_le_of_reachesIn machine timed
  refine ⟨⟨fun i => (work i).trans beforeHalt, ?_⟩, ?_⟩
  · omega
  · omega

namespace ReadoutBootMachines

/-- One polynomial in the address space bounds every phase of the startup sequence. -/
noncomputable def spacePolynomial (m : ReadoutBootMachines) (constant : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let b := Polynomial.C 3 * X
  let first := b + m.request.timeBound.comp b + Polynomial.C 2
  let query := Polynomial.C 3 * first + Polynomial.C 10 * X + Polynomial.C 10
  let descriptor := query + Polynomial.C 5 * X + Polynomial.C constant * X + Polynomial.C 2
  Polynomial.C 160 * X + query + (Polynomial.C 3 * descriptor + Polynomial.C 12 * X +
    Polynomial.C 10)

private theorem short_header_bound (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : Fin circuit.resultCount) :
    (pair shape index.val.bits).length ≤ 3 * circuit.addressSpace shape.length := by
  have hi := Nat.size_le_size (index.isLt.le.trans circuit.resultCount_le)
  simp only [pair_length, Nat.size_eq_bits_len, ParallelBitCircuit.addressSpace]
  omega

private theorem entry_markers (m : ReadoutBootMachines) (word : List Bool) :
    (m.entry word).Markers :=
  ⟨registerWord_invariant word, fun _ => startInvariant_initNil.move .right,
    startInvariant_initNil.move .right⟩

private theorem header_frame_elsewhere (m : ReadoutBootMachines) (header tail : List Bool)
    {i : Fin m.count} (other : i ≠ m.headerSlot) :
    ((readoutHeaderExit header tail).embed m.headerSlots (fun _ => parkedBlank)).work i =
      parkedBlank :=
  MachineTapes.embed_outside _ _ _ (by
    rintro ⟨j, h⟩
    exact other h.symm)

/-- Startup exposes the header and dimensions without copying the literal suffix.
The descriptor can take any finite time inside its own workspace block. -/
theorem run (m : ReadoutBootMachines) (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : Fin circuit.resultCount) (literals : List Bool) (constant : ℕ)
    (writes : TranscribesWithin m.descriptor (pair shape [false]) circuit.dimensions
      (constant * circuit.addressSpace shape.length)) :
    let word := indexedReadRequest shape index.val literals
    ∃ last, WorkspaceBetween m.machine (m.entry word) last word.length
        ((m.spacePolynomial constant).eval (circuit.addressSpace shape.length)) ∧
      last.input = registerWord word ∧ last.output = parkedBlank ∧ last.Parked ∧ last.Markers ∧
      last.work m.headerSlot = registerWord (pair shape index.val.bits) ∧
      last.work m.dimensionsSlot = registerWord circuit.dimensions := by
  let header := pair shape index.val.bits
  let word := indexedReadRequest shape index.val literals
  let input := registerWord word
  let packet := pair shape [false]
  let A := circuit.addressSpace shape.length
  let b1 := 3 * A + m.request.timeBound.eval (3 * A) + 2
  let querySpace := 3 * b1 + 10 * A + 10
  let b2 := querySpace + 5 * A + constant * A + 2
  let descriptorSpace := 3 * b2 + 12 * A + 10
  let total := 160 * A + querySpace + descriptorSpace
  have hA : 1 ≤ A := by unfold A ParallelBitCircuit.addressSpace; omega
  have hHeader : header.length ≤ 3 * A := short_header_bound circuit shape index
  have hPacket : packet.length ≤ 5 * A :=
    (ParallelDescriptionQuery.dimensions (circuit := circuit)).request_length_le shape
  have hDims : circuit.dimensions.length ≤ 6 * A :=
    (ParallelDescriptionQuery.dimensions (circuit := circuit)).answer_length_le shape
  have exactBudget : (m.spacePolynomial constant).eval A = total := by
    simp [spacePolynomial, total, descriptorSpace, b2, querySpace, b1, Polynomial.eval_comp]
  change ∃ last, WorkspaceBetween m.machine (m.entry word) last word.length
      ((m.spacePolynomial constant).eval A) ∧ _
  rw [exactBudget]
  let headerFirst := (readoutHeaderEntry header literals).embed m.headerSlots (fun _ => parkedBlank)
  let headerLast := (readoutHeaderExit header literals).embed m.headerSlots (fun _ => parkedBlank)
  have headerEntry : headerFirst = m.entry word := by
    refine MachineTapes.ext_work (a := headerFirst) (b := m.entry word) rfl ?_ rfl
    intro i
    by_cases h : i ∈ Set.range m.headerSlots
    · obtain ⟨j, rfl⟩ := h
      exact MachineTapes.embed_at _ _ _ _
    · exact MachineTapes.embed_outside _ _ _ h
  have headerBound : 40 * (header.length + 1) ≤ 160 * A := by omega
  have headerRun : WorkspaceBetween (embedWorkTM readoutHeaderTM m.headerSlots)
      (m.entry word) headerLast word.length (160 * A) := by
    have runHeader := (readoutHeader_between header literals).mono headerBound
    have embedded := runHeader.embed m.headerSlots (fun _ => parkedBlank)
      (fun _ _ => parked_parkedBlank) (fun _ _ => show 1 ≤ 160 * A by omega)
    exact headerEntry ▸ embedded
  have headerMarkers := headerRun.markers (m.entry_markers word)
  have headerSlot : headerLast.work m.headerSlot = registerWord header :=
    MachineTapes.embed_at _ _ _ (0 : Fin 1)
  have headerScratch (i : Fin m.count) (diff : i ≠ m.headerSlot) :
      headerLast.work i = parkedBlank := m.header_frame_elsewhere header literals diff
  have headerHead (i : Fin m.count) : (headerLast.work i).head = 1 := by
    by_cases he : i = m.headerSlot
    · rw [he, headerSlot]
      rfl
    · rw [headerScratch i he]
      rfl
  have headerParked : headerLast.Parked :=
    ⟨registerWord_parked word, fun i => ⟨(headerHead i).ge, (headerMarkers.2.1 i).2⟩,
      parked_parkedBlank⟩
  have requestEq : readoutDimensionsRequest header = packet := by
    simp only [readoutDimensionsRequest, header, pairFst_pair, packet]
  have requestWrites : TranscribesWithin m.request.machine header packet
      (m.request.timeBound.eval header.length) := requestEq ▸ m.request.transcribesWithin header
  have requestRunBound : header.length + m.request.timeBound.eval header.length + 2 ≤ b1 := by
    have ht : m.request.timeBound.eval header.length ≤ m.request.timeBound.eval (3 * A) :=
      polynomial_eval_mono_nat m.request.timeBound hHeader
    unfold b1
    omega
  have request_ne_header : m.requestSlot ≠ m.headerSlot :=
    fun eq => (show (1 : ℕ) ≠ 0 from by decide) (congrArg Fin.val eq)
  obtain ⟨afterRequest, requestRaw, requestInput, requestOutput, requestParked, requestMarkers,
      savedHeader, savedRequest, requestOutside⟩ :=
    readoutCall_between m.request.machine m.requestSlots m.requestSlot m.requestSlot_outside
      headerLast.work (fun i _ => headerParked.2.1 i) (fun i _ => headerMarkers.2.1 i)
      (transcribesWithin_qstart_ne_qhalt requestWrites (by simp [packet, pair_length]))
      requestWrites input (registerWord_parked word) (registerWord_invariant word)
      word.length b1 (show 1 ≤ word.length + 1 by omega) requestRunBound
      (fun i _ => by rw [headerHead]; unfold b1; omega)
      (headerScratch m.requestSlot request_ne_header)
  have onHeader : (shortCallbackEntry m.request.machine input header).embed
      m.requestSlots headerLast.work = headerLast := by
    refine shortCallback_embed_eq m.request.machine m.requestSlots headerLast header input
      rfl rfl ?_ ?_
    · rw [m.requestSlots_input]
      exact headerSlot
    · intro j h
      apply headerScratch
      intro e
      apply h
      apply m.requestSlots.injective
      exact e.trans m.requestSlots_input.symm
  have requestRun : WorkspaceBetween (readoutCallTM m.request.machine m.requestSlots m.requestSlot)
      headerLast afterRequest word.length querySpace :=
    (onHeader ▸ requestRaw).mono (by unfold querySpace; omega)
  have requestHead (i : Fin m.count) : (afterRequest.work i).head ≤ querySpace := by
    obtain ⟨_, steps⟩ := requestRun.2
    exact (requestRun.1 _ (TM.reaches_of_reachesIn steps)).1.1 i
  have dimensionsBlank : afterRequest.work m.dimensionsSlot = parkedBlank := by
    rw [requestOutside _ m.dimensionsSlot_outside_request
      (fun eq => (show (2 : ℕ) ≠ 1 from by decide) (congrArg Fin.val eq))]
    exact headerScratch _ (fun eq => (show (2 : ℕ) ≠ 0 from by decide) (congrArg Fin.val eq))
  have descNonempty : 0 < circuit.dimensions.length := by
    simp only [ParallelBitCircuit.dimensions, pair_length]
    omega
  have descriptorWrites : TranscribesWithin m.descriptor packet circuit.dimensions
      (constant * A) := writes
  have descriptorFits : packet.length + constant * A + 2 ≤ b2 := by
    unfold b2
    omega
  obtain ⟨last, descRaw, descInput, descOutput, descParked, descMarkers, _, dims,
      descOutside⟩ :=
    readoutCall_between m.descriptor m.descriptorSlots m.dimensionsSlot
      m.dimensionsSlot_outside_descriptor
      afterRequest.work (fun i _ => requestParked.2.1 i) (fun i _ => requestMarkers.2.1 i)
      (transcribesWithin_qstart_ne_qhalt descriptorWrites descNonempty) descriptorWrites input
      (registerWord_parked word) (registerWord_invariant word) word.length b2
      (show 1 ≤ word.length + 1 by omega) descriptorFits
      (fun i _ => (requestHead i).trans (by unfold b2; omega)) dimensionsBlank
  have onDescriptor : (shortCallbackEntry m.descriptor input packet).embed
      m.descriptorSlots afterRequest.work = afterRequest := by
    refine shortCallback_embed_eq m.descriptor m.descriptorSlots afterRequest packet input
      requestInput requestOutput ?_ ?_
    · rw [m.descriptorSlots_input]
      exact savedRequest
    · intro j distinct
      rw [requestOutside _ (m.descriptorSlots_outside_request j)]
      · apply headerScratch
        intro e
        exact m.headerSlot_outside_descriptor ⟨j, e⟩
      · intro e
        apply distinct
        apply m.descriptorSlots.injective
        exact e.trans m.descriptorSlots_input.symm
  have descriptorRun :
      WorkspaceBetween (readoutCallTM m.descriptor m.descriptorSlots m.dimensionsSlot)
      afterRequest last word.length descriptorSpace :=
    (onDescriptor ▸ descRaw).mono (by unfold descriptorSpace; omega)
  have requestThenDescriptor := (requestRun.mono
    (by unfold total; omega : querySpace ≤ total)).seq_parked
    (by unfold total; omega) (headerMarkers.cfg _) requestParked
    (descriptorRun.mono (by unfold total; omega))
  have joined := (headerRun.mono (by unfold total; omega : 160 * A ≤ total)).seq_parked
    (by unfold total; omega) ((m.entry_markers word).cfg _) headerParked requestThenDescriptor
  have keptHeader : last.work m.headerSlot = registerWord header := by
    rw [descOutside _ m.headerSlot_outside_descriptor
      (fun eq => (show (0 : ℕ) ≠ 2 from by decide) (congrArg Fin.val eq))]
    exact m.requestSlots_input ▸ savedHeader
  exact ⟨last, joined, descInput, descOutput, descParked, descMarkers, keptHeader, dims⟩

end ReadoutBootMachines

end RelativizedClasses
