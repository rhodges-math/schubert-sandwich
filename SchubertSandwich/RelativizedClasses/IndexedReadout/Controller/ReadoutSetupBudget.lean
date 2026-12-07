import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutSetupRun
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.RoundCapacity

/-! # A common polynomial bound for the readout's once-only startup -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace ReadoutSetup

private theorem header_size (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : Fin circuit.resultCount) :
    (pair shape index.val.bits).length ≤ 3 * circuit.addressSpace shape.length := by
  have indexLen := Nat.size_le_size (index.isLt.le.trans circuit.resultCount_le)
  simp only [pair_length, Nat.size_eq_bits_len, ParallelBitCircuit.addressSpace]
  omega

/-- Allocate one fixed polynomial peak for the boot transcriber, both short transforms, and the
single binary-to-unary expansion of the reset budget. -/
theorem exists_setupBudget (s : ReadoutSetup) (callbackConstant : ℕ) :
    ∃ coefficient exponent : ℕ, 0 < coefficient ∧ 0 < exponent ∧
      ∀ (circuit : ParallelBitCircuit) (shape : List Bool) (index : Fin circuit.resultCount),
        SetupBudget s circuit shape index callbackConstant
          (coefficient * readoutWorkspaceScale circuit shape ^ exponent) := by
  obtain ⟨a, p, ap, hb⟩ := registerPolynomial_bound (s.boot.spacePolynomial callbackConstant) 1
  obtain ⟨b, q, bp, hf⟩ := registerPolynomial_bound initialPackedReadoutTransform.timeBound 20
  obtain ⟨c, r, cp, hc⟩ := registerPolynomial_bound s.capacityTransform.timeBound 20
  let C := a + b + c + 4 * s.coefficient + 250
  let power := max 1 (max s.exponent (max p (max q r)))
  refine ⟨C, power, by dsimp [C]; omega, by dsimp [power]; omega, ?_⟩
  intro circuit shape index
  let A := circuit.addressSpace shape.length
  let W := readoutWorkspaceScale circuit shape
  let H := s.coefficient * W ^ s.exponent
  let B := C * W ^ power
  let header := pair shape index.val.bits
  let packet := pair header circuit.dimensions
  let bits := readoutResetCapacityCode s.coefficient s.exponent packet
  have aPos : 1 ≤ A := by unfold A ParallelBitCircuit.addressSpace; omega
  have grow : A ≤ W := Nat.le_mul_of_pos_left _ (by omega : 0 < circuit.depth + 1)
  have wPos : 1 ≤ W := aPos.trans grow
  have powerPos (i : ℕ) : 1 ≤ W ^ i := by
    have positive : 0 < W ^ i := Nat.pow_pos (by omega)
    exact positive
  have lift {m e : ℕ} (smaller : m ≤ C) (lower : e ≤ power) :
      m * W ^ e ≤ B :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) lower)).trans
      (Nat.mul_le_mul_right _ smaller)
  have liftAdd {m e extra : ℕ} (smaller : m + extra ≤ C) (lower : e ≤ power) :
      m * W ^ e + extra ≤ B := by
    apply le_trans _ (lift smaller lower)
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left extra (powerPos e)) _
  have headLen : header.length ≤ 3 * A := header_size circuit shape index
  have dimLen : circuit.dimensions.length ≤ 6 * A :=
    (ParallelDescriptionQuery.dimensions (circuit := circuit)).answer_length_le shape
  have packetLen : packet.length ≤ 20 * W := by
    unfold packet
    rw [pair_length]
    omega
  have frameLen : (initialPackedReadoutFrame packet).length ≤ 65 * W := by
    let state : ParallelReadState circuit.width :=
      .read circuit.depth (Fin.castLE circuit.resultCount_le index) []
    have stateBound : state.code.length ≤ 12 * W := by
      have good : state.LayersFit circuit.depth := by simp [state, ParallelReadState.LayersFit]
      have cost := state.code_length_le good
      have more := grow
      unfold W readoutWorkspaceScale at *
      have core : 12 + 4 * circuit.depth.size + 2 * circuit.width.size ≤ 12 * A := by
        unfold A ParallelBitCircuit.addressSpace
        omega
      have enlarged := Nat.mul_le_mul_left (circuit.depth + 1) core
      dsimp [state, ParallelReadState.stackLength] at cost
      calc
        _ ≤ 12 + 4 * circuit.depth.size + 2 * circuit.width.size := by simpa using cost
        _ ≤ 12 * A := core
        _ ≤ _ := by
          change 12 * A ≤ 12 * ((circuit.depth + 1) * A)
          exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    unfold packet header
    rw [initialPackedReadoutFrame_exact]
    exact readoutLoopWord_length_le circuit shape index state stateBound
  have bitsLen : bits.length ≤ H := by
    unfold bits packet header readoutResetCapacityCode
    rw [pairFst_pair, pairSnd_pair, readoutCapacityScale_code, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have eOne : 1 ≤ power := by unfold power; omega
  have eH : s.exponent ≤ power := by unfold power; omega
  have ep : p ≤ power := by unfold power; omega
  have eq' : q ≤ power := by unfold power; omega
  have er : r ≤ power := by unfold power; omega
  have pLimit : (s.boot.spacePolynomial callbackConstant).eval A ≤ B :=
    (hb W wPos A (by simpa only [Nat.one_mul] using grow)).trans
      (lift (by unfold C; omega) ep)
  have fLimit : 1 + initialPackedReadoutTransform.timeBound.eval packet.length ≤ B := by
    have numeric := hf W wPos packet.length packetLen
    exact (by omega : 1 + initialPackedReadoutTransform.timeBound.eval packet.length ≤
      b * W ^ q + 1).trans (liftAdd (by unfold C; omega) eq')
  have cLimit : 1 + s.capacityTransform.timeBound.eval packet.length ≤ B := by
    have numeric := hc W wPos packet.length packetLen
    exact (by omega : 1 + s.capacityTransform.timeBound.eval packet.length ≤ c * W ^ r + 1).trans
      (liftAdd (by unfold C; omega) er)
  have lin : 65 * W + 1 ≤ B := by
    have h := liftAdd (m := 65) (e := 1) (extra := 1) (by unfold C; omega) eOne
    simpa only [pow_one] using h
  refine ⟨pLimit, ?_, ?_, fLimit, ?_, cLimit, ?_, ?_⟩
  · change pairInputWorkTime header circuit.dimensions + 1 ≤ B
    unfold pairInputWorkTime
    omega
  · change packet.length ≤ B
    omega
  · change (initialPackedReadoutFrame packet).length + 1 ≤ B
    omega
  · have h := liftAdd (m := s.coefficient) (e := s.exponent) (extra := 1)
      (by unfold C; omega) eH
    change H + 1 ≤ B at h
    change bits.length + 1 ≤ B
    omega
  · have h := liftAdd (m := 4 * s.coefficient) (e := s.exponent) (extra := 10)
      (by unfold C; omega) eH
    rw [Nat.mul_assoc] at h
    change 4 * H + 10 ≤ B at h
    change 2 * (H + bits.length + 4) + 2 ≤ B
    omega

end ReadoutSetup

end RelativizedClasses
