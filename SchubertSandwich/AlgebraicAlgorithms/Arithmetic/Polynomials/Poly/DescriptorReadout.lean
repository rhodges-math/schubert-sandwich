import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.ReadoutBudget
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ParkedCircuitReadout

/-! # Indexed readout with a polynomial-workspace connection directory -/

namespace RelativizedClasses

open Complexity Complexity.TM

private noncomputable def polynomialDirectoryMachines {k : ℕ} (descriptor : TM k) :
    IndexedReadoutMachines :=
  ⟨k, descriptor, registerTransform packedReadoutTag_mem_FP,
    registerTransform packedReadoutPayload_mem_FP, registerTransform packedReadoutNext_mem_FP⟩

private theorem polynomialReadout_finishWorkspace (m : IndexedReadoutMachines) (scale
    coefficient peak : ℕ)
    (power peakPower : ℕ) (positive : 1 ≤ scale) :
    let global := (5 * m.count + 40) * (coefficient + 5) + 3 * peak + 7
    let exponent := max power peakPower
    (3 * (peak * scale ^ peakPower) + 5 ≤ global * scale ^ exponent) ∧
      m.roundSpace (coefficient * scale ^ power) + 2 ≤ global * scale ^ exponent := by
  let global := (5 * m.count + 40) * (coefficient + 5) + 3 * peak + 7
  let exponent := max power peakPower
  have grows : 0 < scale := by omega
  have powPos : 1 ≤ scale ^ exponent := Nat.pow_pos grows
  have low (e : ℕ) (bound : e ≤ exponent) : scale ^ e ≤ scale ^ exponent :=
    Nat.pow_le_pow_right grows bound
  constructor
  · have enlarged := Nat.mul_le_mul_left peak (low peakPower (le_max_right _ _))
    have a : 3 * (peak * scale ^ peakPower) + 5 ≤ (3 * peak + 5) * scale ^ exponent := by
      rw [Nat.add_mul, Nat.mul_assoc]
      nlinarith
    exact a.trans (Nat.mul_le_mul_right _ (by omega))
  · have enlarged := Nat.mul_le_mul_left coefficient (low power (le_max_left _ _))
    have reset : coefficient * scale ^ power + 5 ≤ (coefficient + 5) * scale ^ exponent := by
      rw [Nat.add_mul]
      nlinarith
    have times := Nat.mul_le_mul_left (5 * m.count + 40) reset
    unfold IndexedReadoutMachines.roundSpace
    rw [← Nat.mul_assoc] at times
    have a : (5 * m.count + 40) * (coefficient * scale ^ power + 5) + 2 ≤
        ((5 * m.count + 40) * (coefficient + 5) + 2) * scale ^ exponent := by
      rw [Nat.add_mul]
      nlinarith
    exact a.trans (Nat.mul_le_mul_right _ (by omega))

/-- A polynomial-space directory on the short address packet composes with
the same indexed readout machine and shares its polynomial workspace bound. -/
theorem polynomialSpaceIndexedReadout :
    ∀ family : ParallelBitFamily, PolynomialSpaceUniform family → IndexedParallelReadout
      family := by
  intro family uniform
  obtain ⟨k, descriptor, constant, degree, _, described⟩ := uniform
  let m := polynomialDirectoryMachines descriptor
  obtain ⟨coefficient, power, _, _, compiledRounds⟩ :=
    m.exists_polynomialRoundCapacity constant degree
  let setup : ReadoutSetup := ⟨m, coefficient, power⟩
  obtain ⟨peak, peakPower, _, _, setupBudgets⟩ :=
    setup.exists_polynomialSetupBudget constant degree
  let preparer := seqTM skipTM setup.parkedSetup
  let evaluator := embedWorkTM m.loop setup.activeSlots
  let global := (5 * m.count + 40) * (coefficient + 5) + 3 * peak + 7
  let exponent := max power peakPower
  refine ⟨setup.count, seqTM preparer evaluator, global, exponent,
    by unfold global; omega, ?_⟩
  intro shape literals index
  let circuit := family shape
  let word := indexedReadRequest shape index.val (List.ofFn literals)
  let scale := readoutWorkspaceScale circuit shape
  let cap := coefficient * scale ^ power
  let peakBudget := peak * scale ^ peakPower
  let bound := global * scale ^ exponent
  let header := pair shape index.val.bits
  let initial := initialPackedReadoutFrame (pair header circuit.dimensions)
  let callbackConstant := constant * circuit.addressSpace shape.length ^ degree
  have description (query : ParallelDescriptionQuery circuit) :
      TranscribesWithin descriptor (pair shape query.code) query.answer
        (callbackConstant * circuit.addressSpace shape.length) := by
    simpa only [callbackConstant, pow_succ, mul_assoc] using described shape query
  have setupBudget : setup.SetupBudget circuit shape index callbackConstant peakBudget :=
    setupBudgets circuit shape index
  obtain ⟨capPos, transcriberFit, linearFit, tagTime, payloadTime, updateTime⟩ :=
    compiledRounds circuit shape
  have dimOutput : TranscribesWithin descriptor (pair shape [false]) circuit.dimensions
      (callbackConstant * circuit.addressSpace shape.length) :=
    description .dimensions
  have nonempty : 0 < circuit.dimensions.length := by
    simp only [ParallelBitCircuit.dimensions, pair_length]
    omega
  have active : descriptor.qstart ≠ descriptor.qhalt :=
    transcribesWithin_qstart_ne_qhalt dimOutput nonempty
  have scaled := polynomialReadout_finishWorkspace m scale coefficient peak power peakPower
    (readoutWorkspaceScale_pos circuit shape)
  have setupFits : 3 * peakBudget + 5 ≤ bound := scaled.1
  have loopFits : m.roundSpace cap + 2 ≤ bound := scaled.2
  have positiveSpace : 1 ≤ bound := by omega
  obtain ⟨env, constructed, parked, _, sameTapes⟩ :=
    setup.parkedSetup_run circuit shape index (List.ofFn literals) callbackConstant peakBudget
      dimOutput setupBudget
  have parkedStart : (parkedMachineTapes setup.count word).Parked :=
    ⟨registerWord_parked word, fun _ => registerWord_parked [], registerWord_parked []⟩
  have start := (parkInitialMachineTapes_run setup.count word).mono positiveSpace
  have prepared := start.seq_parked positiveSpace ((initialMachineTapes_markers _ _).cfg _)
    parkedStart (constructed.mono setupFits)
  have retired (i : Fin setup.count) (_ : i ∉ Set.range setup.activeSlots) :
      (env.work i).head ≤ bound := by
    obtain ⟨time, run⟩ := prepared.2
    exact (prepared.1 _ (TM.reaches_of_reachesIn run)).1.1 i
  have evaluated := m.loop_run callbackConstant cap active circuit shape index literals
    description capPos transcriberFit linearFit tagTime payloadTime updateTime
  let startLocal := (m.boundary word initial cap).atState m.loop.qstart
  have startGlobal :
      env.atState evaluator.qstart = embedWorkCfg m.loop setup.activeSlots env.work startLocal := by
    exact (congrArg (fun tapes => tapes.atState evaluator.qstart) sameTapes).trans rfl
  have space : ∀ cfg, evaluator.reaches (env.atState evaluator.qstart) cfg →
      cfg.WithinDecisionSpace word.length bound := by
    rw [startGlobal]
    exact embedWork_keepsWindow setup.activeSlots env.work (fun i _ => parked.2.1 i)
      retired startLocal (fun cfg run => decisionWindow_mono (evaluated.1 cfg run) loopFits)
  obtain ⟨done, reached, stopped, verdict⟩ := evaluated.2
  obtain ⟨steps, run⟩ := m.loop.reaches_to_reachesIn reached
  have externalRun := embedWork_reachesIn setup.activeSlots env.work (fun i _ => parked.2.1 i)
    run
  have endpoint : ∃ done, evaluator.reaches (env.atState evaluator.qstart) done ∧
      evaluator.halted done ∧ done.output.cells 1 = Γ.ofBool (circuit.eval literals index) := by
    rw [startGlobal]
    exact ⟨embedWorkCfg m.loop setup.activeSlots env.work done,
      TM.reaches_of_reachesIn externalRun, stopped, verdict⟩
  exact decidesBitAfterSetup preparer evaluator word env positiveSpace parked prepared space
    (circuit.eval literals index) endpoint

end RelativizedClasses
