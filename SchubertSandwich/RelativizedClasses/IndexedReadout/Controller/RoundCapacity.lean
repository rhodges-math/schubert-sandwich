import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutRoundVerified
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutResetBudget
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutCanonicalReply

/-! # One polynomial capacity for all evaluation rounds -/

namespace RelativizedClasses

open Complexity Complexity.TM

private theorem readoutScale_positive (circuit : ParallelBitCircuit) (shape : List Bool) :
    1 ≤ readoutWorkspaceScale circuit shape := by
  have h : 0 < readoutWorkspaceScale circuit shape := by
    unfold readoutWorkspaceScale ParallelBitCircuit.addressSpace
    positivity
  exact h

private theorem addressSpace_le_scale (circuit : ParallelBitCircuit) (shape : List Bool) :
    circuit.addressSpace shape.length ≤ readoutWorkspaceScale circuit shape := by
  unfold readoutWorkspaceScale
  exact Nat.le_mul_of_pos_left _ (by omega)

/-- A packed loop word has length at most 65 times the readout scale. -/
theorem readoutLoopWord_length_le (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : Fin circuit.resultCount) (state : ParallelReadState circuit.width)
    (fits : state.code.length ≤ 12 * readoutWorkspaceScale circuit shape) :
    (packedReadoutFrame (readoutEnvironment circuit shape index.val) state).length ≤
      65 * readoutWorkspaceScale circuit shape := by
  have s := readoutScale_positive circuit shape
  have w := readoutFrame_length_le circuit shape index state fits
  unfold packedReadoutFrame
  split
  · simp only [List.length_cons, List.length_nil]
    omega
  · simp only [List.length_cons]
    omega

private theorem readoutReplyLength (circuit : ParallelBitCircuit) (shape : List Bool)
    (literals : Fin circuit.literalCount → Bool) (state : ParallelReadState circuit.width)
    (layerFits : state.LayersFit circuit.depth) :
    (circuit.parkedReply literals state).length ≤ 6 * circuit.addressSpace shape.length := by
  have positive : 1 ≤ circuit.addressSpace shape.length := by
    unfold ParallelBitCircuit.addressSpace
    omega
  cases state with
  | ret bit stack =>
    simp [ParallelBitCircuit.parkedReply, ParallelBitCircuit.readoutAnswer]
  | read layer wire stack =>
    cases layer with
    | zero =>
      simp only [ParallelBitCircuit.parkedReply]
      split
      · simp only [List.length_cons, List.length_nil]
        omega
      · exact Nat.zero_le _
    | succ layer =>
      have within : layer < circuit.depth := by
        have := layerFits.1
        omega
      have estimate := (ParallelDescriptionQuery.instruction (⟨layer, within⟩ : Fin circuit.depth)
        wire).answer_length_le shape
      simpa [ParallelBitCircuit.parkedReply, ParallelBitCircuit.readoutAnswer, within,
        ParallelDescriptionQuery.answer] using estimate

private theorem actionPayloadFits {k : ℕ} {descriptor : TM k} {input answer : List Bool}
    {capacity : ℕ} {action : ReadoutAction} (cap : 1 ≤ capacity)
    (valid : action.AnsweredWithin descriptor input capacity answer) :
    (action.code.drop 2).length + 1 ≤ capacity := by
  cases action with
  | returned bit => exact False.elim valid
  | internal => exact cap
  | descriptor packet =>
    obtain ⟨workspace, fits, _⟩ := valid
    change packet.length + 1 ≤ capacity
    omega
  | literal address =>
    obtain ⟨_, fits, _⟩ := valid
    change address.length + 1 ≤ capacity
    omega

/-- The same power bound covers every frame, packet and fixed arithmetic routine in an evaluation.
-/
theorem IndexedReadoutMachines.exists_roundCapacity (m : IndexedReadoutMachines)
    (callbackConstant : ℕ) :
    ∃ coefficient exponent : ℕ, 0 < coefficient ∧ 0 < exponent ∧
      ∀ (circuit : ParallelBitCircuit) (shape : List Bool)
        (scale : ℕ), scale = readoutWorkspaceScale circuit shape →
        let H := coefficient * scale ^ exponent
        3 ≤ H ∧ (callbackConstant + 13) * circuit.addressSpace shape.length ≤ H ∧
          200 * scale + 1 ≤ H ∧
          (∀ width ≤ 200 * scale, 1 + m.tag.timeBound.eval width ≤ H) ∧
          (∀ width ≤ 200 * scale, 1 + m.payload.timeBound.eval width ≤ H) ∧
          (∀ width ≤ 200 * scale, 1 + m.update.timeBound.eval width ≤ H) := by
  obtain ⟨a, p, ap, ht⟩ := registerPolynomial_bound m.tag.timeBound 200
  obtain ⟨b, q, bp, hp⟩ := registerPolynomial_bound m.payload.timeBound 200
  obtain ⟨c, r, cp, hu⟩ := registerPolynomial_bound m.update.timeBound 200
  let coefficient := callbackConstant + 220 + a + b + c
  let exponent := max 1 (max p (max q r))
  refine ⟨coefficient, exponent, by dsimp [coefficient]; omega, by dsimp [exponent]; omega, ?_⟩
  intro circuit shape scale equal
  subst scale
  let s := readoutWorkspaceScale circuit shape
  let P := s ^ exponent
  have spos := readoutScale_positive circuit shape
  have ppos : 1 ≤ P := Nat.pow_pos (by omega)
  have baseFits : s ≤ P := by
    change s ≤ s ^ exponent
    nth_rw 1 [← pow_one s]
    apply Nat.pow_le_pow_right (by omega)
    dsimp [exponent]
    omega
  have aff := addressSpace_le_scale circuit shape
  have scaled : (callbackConstant + 13) * circuit.addressSpace shape.length ≤
      coefficient * P := by
    exact (Nat.mul_le_mul_left _ (aff.trans baseFits)).trans
      (Nat.mul_le_mul_right _ (by dsimp [coefficient]; omega))
  have linear : 200 * s + 1 ≤ coefficient * P := by
    have lower := Nat.mul_le_mul_left 200 baseFits
    have upper := Nat.mul_le_mul_right P (show 201 ≤ coefficient by dsimp [coefficient]; omega)
    omega
  have budget {cost : Polynomial ℕ} {magnitude power : ℕ}
      (fits : ∀ width ≤ 200 * s, cost.eval width ≤ magnitude * s ^ power)
      (coeffFits : magnitude + 1 ≤ coefficient) (powFits : power ≤ exponent) :
      ∀ width ≤ 200 * s, 1 + cost.eval width ≤ coefficient * P := by
    intro n nfit
    have lower : cost.eval n ≤ magnitude * P := (fits n nfit).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) powFits))
    have upper := Nat.mul_le_mul_right P coeffFits
    rw [Nat.add_mul, Nat.one_mul] at upper
    omega
  exact ⟨by change 3 ≤ coefficient * P; omega, scaled, linear,
    budget (ht s spos) (by dsimp [coefficient]; omega)
      (by dsimp [exponent]; omega),
    budget (hp s spos) (by dsimp [coefficient]; omega) (by dsimp [exponent]; omega),
    budget (hu s spos) (by dsimp [coefficient]; omega) (by dsimp [exponent]; omega)⟩

/-- A live canonical state uses one checked readout round under the common capacity budget. -/
theorem IndexedReadoutMachines.canonicalRound_run (m : IndexedReadoutMachines)
    (callbackConstant capacity : ℕ) (desc : m.descriptor.qstart ≠ m.descriptor.qhalt)
    (circuit : ParallelBitCircuit) (shape : List Bool) (index : Fin circuit.resultCount)
    (literals : Fin circuit.literalCount → Bool) (old next : ParallelReadState circuit.width)
    (layers : old.LayersFit circuit.depth)
    (oldLength : old.code.length ≤ 12 * readoutWorkspaceScale circuit shape)
    (nextLength : next.code.length ≤ 12 * readoutWorkspaceScale circuit shape)
    (transition : circuit.readStep literals old = some next)
    (descriptions : ∀ query : ParallelDescriptionQuery circuit,
      TranscribesWithin m.descriptor (pair shape query.code) query.answer
        (callbackConstant * circuit.addressSpace shape.length))
    (positive : 3 ≤ capacity)
    (describerFits : (callbackConstant + 13) * circuit.addressSpace shape.length ≤ capacity)
    (linear : 200 * readoutWorkspaceScale circuit shape + 1 ≤ capacity)
    (tagTime : ∀ width ≤ 200 * readoutWorkspaceScale circuit shape,
      1 + m.tag.timeBound.eval width ≤ capacity)
    (payloadTime : ∀ width ≤ 200 * readoutWorkspaceScale circuit shape,
      1 + m.payload.timeBound.eval width ≤ capacity)
    (updateTime : ∀ width ≤ 200 * readoutWorkspaceScale circuit shape,
      1 + m.update.timeBound.eval width ≤ capacity) :
    let input := indexedReadRequest shape index.val (List.ofFn literals)
    let env := readoutEnvironment circuit shape index.val
    WorkspaceBetween m.round (m.boundary input (packedReadoutFrame env old) capacity)
      (m.boundary input (packedReadoutFrame env next) capacity)
      input.length (m.roundSpace capacity) := by
  let input := indexedReadRequest shape index.val (List.ofFn literals)
  let env := readoutEnvironment circuit shape index.val
  let live := packedReadoutFrame env old
  let reply := circuit.parkedReply literals old
  have active : ∀ bit, old ≠ .ret bit [] := by
    intro bit equal
    subst old
    simp [ParallelBitCircuit.readStep] at transition
  have valid := readoutReply_is_valid m.descriptor circuit shape index literals old layers
    active callbackConstant capacity describerFits descriptions
  have validLive :
      (readoutAction (live.drop 1)).AnsweredWithin m.descriptor input capacity reply := by
    unfold live
    rw [packedReadoutFrame_active env old active]
    exact valid
  have shapeFit := addressSpace_le_scale circuit shape
  have scalePos := readoutScale_positive circuit shape
  have liveLen := readoutLoopWord_length_le circuit shape index old oldLength
  have replyLen := readoutReplyLength circuit shape literals old layers
  have nextLen := readoutLoopWord_length_le circuit shape index next nextLength
  change live.length ≤ 65 * readoutWorkspaceScale circuit shape at liveLen
  change reply.length ≤ 6 * circuit.addressSpace shape.length at replyLen
  have liveFit : live.length ≤ 200 * readoutWorkspaceScale circuit shape := by omega
  have packetFit : (pair live reply).length ≤ 200 * readoutWorkspaceScale circuit shape := by
    rw [pair_length]
    omega
  have pairFit : pairInputWorkTime live reply + 1 ≤ capacity := by
    unfold pairInputWorkTime
    omega
  have stepped : packedReadoutNext (pair live reply) = packedReadoutFrame env next :=
    packedReadoutNext_parkedReply env literals active transition
  have nextFit : (packedReadoutNext (pair live reply)).length + 1 ≤ capacity := by
    rw [stepped]
    exact Nat.le_trans (Nat.succ_le_succ nextLen) (by omega)
  change WorkspaceBetween m.round (m.boundary input live capacity)
    (m.boundary input (packedReadoutFrame env next) capacity) input.length (m.roundSpace capacity)
  rw [← stepped]
  exact m.round_run input live reply capacity positive desc validLive
    (by omega) (by omega) (tagTime _ liveFit) (payloadTime _ liveFit)
    (actionPayloadFits (by omega) validLive) pairFit (updateTime _ packetFit) nextFit

end RelativizedClasses
