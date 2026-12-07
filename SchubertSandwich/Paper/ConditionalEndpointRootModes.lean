import SchubertSandwich.Paper.ConditionalEndpointRootReadout
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.ShapeBranch

/-! # One virtual root machine for both magnitude and sign requests -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses

private def endpointRootModeSchedule (root : NeffRealRootCircuit) (word : List Bool) :
    LayerSchedule :=
  if word[0]?.getD false then endpointRootSchedule root (word.drop 1)
  else root.schedule (pairFst (word.drop 1))

private theorem endpointRootMode_directory (root : NeffRealRootCircuit) :
    LayerDirectory (endpointRootModeSchedule root) := by
  let rest (word : List Bool) := word.drop 1
  let base (word : List Bool) := pairFst (rest word)
  have tail := drop_mem_FP id_mem_FP (.const 1)
  have shape := mem_FP_comp tail pairFst_mem_FP
  have sign := root.gateDirectory
  have magnitude := endpointRootSchedule_directory root
  exact LayerDirectory.branch (FPPred.getBit id_mem_FP (.const 0))
    ⟨magnitude.literalCount.comp tail, magnitude.resultCount.comp tail, magnitude.depth.comp tail,
      magnitude.width.comp tail, fun hs => magnitude.router (mem_FP_comp (g := rest) hs tail)⟩
    ⟨sign.literalCount.comp shape, sign.resultCount.comp shape, sign.depth.comp shape,
      sign.width.comp shape, fun hs => sign.router (mem_FP_comp (g := base) hs shape)⟩

private theorem workspace_cons_le (S : LayerSchedule) (word : List Bool) (flag : Bool) :
    readoutWorkspaceScale S.circuit (flag :: word) ≤ 2 * readoutWorkspaceScale S.circuit word := by
  unfold readoutWorkspaceScale ParallelBitCircuit.addressSpace
  rw [Nat.mul_left_comm 2]
  apply Nat.mul_le_mul_left
  simp only [List.length_cons]
  omega

private theorem workspace_enlargedShape (S : LayerSchedule) (data : RootApproximationData)
    (index : Fin data.degree) :
    readoutWorkspaceScale S.circuit (endpointRootCircuitShape data index) ≤
      7 * readoutWorkspaceScale S.circuit data.shape := by
  unfold readoutWorkspaceScale ParallelBitCircuit.addressSpace
  rw [Nat.mul_left_comm 7]
  apply Nat.mul_le_mul_left
  have hbits : index.val.bits.length ≤ data.shape.length := by
    have h : index.val.size ≤ data.degree.size := Nat.size_le_size index.isLt.le
    simp only [RootApproximationData.shape, pair_length, Nat.size_eq_bits_len]
    omega
  simp only [endpointRootCircuitShape, pair_length]
  omega

section

attribute [local irreducible] endpointRootSchedule

/-- Both modes use the same finite indexed machine and the same polynomial workspace bound.
The magnitude mode returns a magnitude bit of the selected approximant, and the sign mode returns
its sign. -/
theorem endpointRootIndexedModes :
    ∃ (tapes : ℕ) (machine : TM tapes) (constant power : ℕ), 0 < constant ∧
      ∀ (data : RootApproximationData) (index : Fin data.degree),
        let shape := endpointRootCircuitShape data index
        let result := (data.neffRealNumerators index).1
        (∀ bit : Fin data.numeratorBits,
          DecidesBitWithin machine (indexedReadRequest (true :: shape) bit.val data.literals)
            (result.natAbs.testBit bit.val) (constant * data.parameterSize ^ power)) ∧
        DecidesBitWithin machine (indexedReadRequest (false :: shape)
          (data.bitIndex index false 0) data.literals) (decide (result < 0))
          (constant * data.parameterSize ^ power) := by
  obtain ⟨root⟩ := neffUniformRealRootCircuit
  let family (word : List Bool) := (endpointRootModeSchedule root word).circuit
  have uniform := polynomialSpaceUniform_of_directoryFP family
    (endpointRootMode_directory root).answer_mem_FP
  obtain ⟨tapes, machine, c, p, positive, reads⟩ := polynomialSpaceIndexedReadout family uniform
  obtain ⟨a, k, ha, cost⟩ := endpointRootSchedule_resources root
  let B := 2 * a + 14 * root.coefficient
  let e := max k root.power
  have bPos : 0 < B := by dsimp [B]; omega
  refine ⟨tapes, machine, c * B ^ p, e * p, Nat.mul_pos positive (Nat.pow_pos bPos), ?_⟩
  intro data index shape result
  have pos : 0 < data.parameterSize := by unfold RootApproximationData.parameterSize; omega
  have mag : family (true :: shape) = (endpointRootSchedule root shape).circuit := rfl
  have sign : family (false :: shape) = (root.schedule data.shape).circuit := by
    simp only [family, endpointRootModeSchedule, List.getElem?_cons_zero, Option.getD_some,
      Bool.false_eq_true, ite_false, List.drop_succ_cons, List.drop_zero, shape,
      endpointRootCircuitShape, pairFst_pair]
  have magBound : readoutWorkspaceScale (family (true :: shape)) (true :: shape) ≤
      B * data.parameterSize ^ e := by
    rw [mag]
    apply (workspace_cons_le _ shape true).trans
    exact (Nat.mul_le_mul_left 2 (cost data index)).trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul (by unfold B; omega) (Nat.pow_le_pow_right pos (le_max_left _ _)))
  have signBound : readoutWorkspaceScale (family (false :: shape)) (false :: shape) ≤
      B * data.parameterSize ^ e := by
    rw [sign]
    apply (workspace_cons_le _ shape false).trans
    apply (Nat.mul_le_mul_left 2 (workspace_enlargedShape _ data index)).trans
    apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 7 (root.cost data))).trans
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul (by unfold B; omega) (Nat.pow_le_pow_right pos (le_max_right _ _))
  have read {word : List Bool} (S : LayerSchedule) (eq : family word = S.circuit)
      (fit : S.literalCount = data.literals.length) (port : Fin S.resultCount)
      (bound : readoutWorkspaceScale (family word) word ≤ B * data.parameterSize ^ e) :
      DecidesBitWithin machine (indexedReadRequest word port.val data.literals)
        (S.circuit.eval (data.circuitInputs S.circuit fit) port) (c * B ^ p * data.parameterSize ^
          (e * p)) := by
    have run := reads word
    rw [eq] at run bound
    have h := run (data.circuitInputs S.circuit fit) port
    rw [RootApproximationData.circuitInputs_toList] at h
    refine ⟨fun cfg visit => decisionWindow_mono (h.1 cfg visit) ?_, h.2⟩
    exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left bound p)).trans_eq
      (by rw [mul_pow, pow_mul, mul_assoc])
  constructor
  · intro bit
    have h := read (endpointRootSchedule root shape) mag (endpointRootSchedule_inputFit root data
      index)
      (endpointRootSchedulePort root data index bit) magBound
    rw [endpointRootSchedule_eval root data index bit] at h
    exact h
  · let S := root.schedule data.shape
    let address := data.bitIndex index false 0
    have fits : address < S.resultCount := by
      rw [root.outputFit]
      exact data.bitIndex_lt index false 0
    have h := read S sign (root.inputFit data) ⟨address, fits⟩ signBound
    rw [root.evaluates data index false 0] at h
    exact h

end

end Sandwich
