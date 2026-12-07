import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutSetupBudget

/-! # Setup and round capacities for polynomial-space circuit directories -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A connection directory with polynomial workspace in the short address packet.
The given exponent is one less than the bound's degree. -/
def PolynomialSpaceUniform (family : ParallelBitFamily) : Prop :=
  ∃ (k : ℕ) (machine : TM k) (constant power : ℕ), 0 < constant ∧
    ∀ (shape : List Bool) (query : ParallelDescriptionQuery (family shape)),
      TranscribesWithin machine (pair shape query.code) query.answer
        (constant * (family shape).addressSpace shape.length ^ (power + 1))

/-- Every readout has positive address scale, including a zero-depth circuit. -/
theorem readoutWorkspaceScale_pos (circuit : ParallelBitCircuit) (shape : List Bool) :
    0 < readoutWorkspaceScale circuit shape := by
  unfold readoutWorkspaceScale ParallelBitCircuit.addressSpace
  positivity

private theorem readoutAddressSpace_le_scale (circuit : ParallelBitCircuit) (shape : List Bool) :
    circuit.addressSpace shape.length ≤ readoutWorkspaceScale circuit shape := by
  unfold readoutWorkspaceScale
  exact Nat.le_mul_of_pos_left _ (by omega)

/-- One reset capacity bounds each fixed transform and every call to a
polynomial-space connection directory. -/
theorem IndexedReadoutMachines.exists_polynomialRoundCapacity (m : IndexedReadoutMachines)
    (constant power : ℕ) :
    ∃ coefficient exponent : ℕ, 0 < coefficient ∧ 0 < exponent ∧
      ∀ (circuit : ParallelBitCircuit) (shape : List Bool),
        let scale := readoutWorkspaceScale circuit shape
        let callbackConstant := constant * circuit.addressSpace shape.length ^ power
        let H := coefficient * scale ^ exponent
        3 ≤ H ∧ (callbackConstant + 13) * circuit.addressSpace shape.length ≤ H ∧
          200 * scale + 1 ≤ H ∧
          (∀ width ≤ 200 * scale, 1 + m.tag.timeBound.eval width ≤ H) ∧
          (∀ width ≤ 200 * scale, 1 + m.payload.timeBound.eval width ≤ H) ∧
          (∀ width ≤ 200 * scale, 1 + m.update.timeBound.eval width ≤ H) := by
  obtain ⟨baseCoefficient, baseExponent, hc, _, baseBounds⟩ := m.exists_roundCapacity 0
  let coefficient := baseCoefficient + constant + 13
  let exponent := max baseExponent (power + 1)
  refine ⟨coefficient, exponent, by dsimp only [coefficient]; omega,
    (Nat.zero_lt_succ power).trans_le (le_max_right _ _), ?_⟩
  intro circuit shape
  let A := circuit.addressSpace shape.length
  let W := readoutWorkspaceScale circuit shape
  let H := coefficient * W ^ exponent
  have hW := readoutWorkspaceScale_pos circuit shape
  have hA := readoutAddressSpace_le_scale circuit shape
  obtain ⟨pos, _, lin, tags, args, update⟩ := baseBounds circuit shape W rfl
  have enlarge : baseCoefficient * W ^ baseExponent ≤ H :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW (le_max_left _ _))).trans
      (Nat.mul_le_mul_right _ (by dsimp only [coefficient]; omega))
  have haPow : A ^ (power + 1) ≤ W ^ exponent :=
    (Nat.pow_le_pow_left hA _).trans (Nat.pow_le_pow_right hW (le_max_right _ _))
  have haOne : A ≤ W ^ exponent := by
    refine hA.trans ?_
    have he : 1 ≤ exponent := (Nat.succ_le_succ (Nat.zero_le power)).trans (le_max_right _ _)
    simpa only [pow_one] using (Nat.pow_le_pow_right hW he)
  have length : (constant * A ^ power + 13) * A ≤ H := calc
    _ = constant * A ^ (power + 1) + 13 * A := by rw [add_mul, pow_succ, mul_assoc]
    _ ≤ constant * W ^ exponent + 13 * W ^ exponent :=
      Nat.add_le_add (Nat.mul_le_mul_left _ haPow) (Nat.mul_le_mul_left _ haOne)
    _ ≤ H := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by dsimp only [coefficient]; omega)
  exact ⟨pos.trans enlarge, length, lin.trans enlarge,
    fun k hk => (tags k hk).trans enlarge, fun k hk => (args k hk).trans enlarge,
    fun k hk => (update k hk).trans enlarge⟩

private theorem readoutBootPolynomial_grow (m : ReadoutBootMachines) (callback width : ℕ) :
    (m.spacePolynomial callback).eval width =
      (m.spacePolynomial 0).eval width + 3 * (callback * width) := by
  simp only [ReadoutBootMachines.spacePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero]
  ring

/-- The setup's fixed transforms are unchanged. The expanded peak covers the
larger descriptor workspace during the one dimensions call. -/
theorem ReadoutSetup.exists_polynomialSetupBudget (s : ReadoutSetup) (constant power : ℕ) :
    ∃ coefficient exponent : ℕ, 0 < coefficient ∧ 0 < exponent ∧
      ∀ (circuit : ParallelBitCircuit) (shape : List Bool) (index : Fin circuit.resultCount),
        s.SetupBudget circuit shape index (constant * circuit.addressSpace shape.length ^ power)
          (coefficient * readoutWorkspaceScale circuit shape ^ exponent) := by
  obtain ⟨baseCoefficient, baseExponent, hc, _, baseBounds⟩ := s.exists_setupBudget 0
  let coefficient := baseCoefficient + 3 * constant
  let exponent := max baseExponent (power + 1)
  refine ⟨coefficient, exponent, by dsimp only [coefficient]; omega,
    (Nat.zero_lt_succ power).trans_le (le_max_right _ _), ?_⟩
  intro circuit shape index
  let A := circuit.addressSpace shape.length
  let W := readoutWorkspaceScale circuit shape
  let B := coefficient * W ^ exponent
  have hW := readoutWorkspaceScale_pos circuit shape
  have hA := readoutAddressSpace_le_scale circuit shape
  let old := baseBounds circuit shape index
  have lift : baseCoefficient * W ^ baseExponent ≤ baseCoefficient * W ^ exponent :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW (le_max_left _ _))
  have widen : baseCoefficient * W ^ baseExponent ≤ B :=
    lift.trans (Nat.mul_le_mul_right _ (by dsimp only [coefficient]; omega))
  have desc : 3 * ((constant * A ^ power) * A) ≤ 3 * constant * W ^ exponent := by
    rw [mul_assoc constant, ← pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hA _).trans (Nat.pow_le_pow_right hW (le_max_right _ _)))
  refine ⟨?_, old.pairTime.trans widen, old.packetFit.trans widen,
    old.frameTime.trans widen, old.frameFit.trans widen, old.capacityTime.trans widen,
    old.capacityFit.trans widen, old.expandFit.trans widen⟩
  change (s.boot.spacePolynomial (constant * A ^ power)).eval A ≤ B
  rw [readoutBootPolynomial_grow]
  have high := Nat.add_le_add (old.bootFit.trans lift) desc
  rwa [← add_mul] at high

end RelativizedClasses
