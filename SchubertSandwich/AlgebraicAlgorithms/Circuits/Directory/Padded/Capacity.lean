import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.Envelope

/-! # Uniform linear capacities for all padded queries -/

namespace RelativizedClasses

open Complexity

private theorem paddedField_clock_value {family : List Bool → LayerSchedule} (h : LayerDirectory
    family)
    (i : Fin 5) (shape : List Bool) (clock : (paddedDirectoryField h i).expand = true) :
    Nat.fromBitsLE ((paddedDirectoryField h i).compute shape) ≤ directoryPaddingBase family
      shape := by
  fin_cases i <;>
    simp [paddedDirectoryField, makeArithmeticField, Nat.fromBitsLE_bits] at clock ⊢
  unfold directoryPaddingBase ParallelBitCircuit.addressSpace
  change (family shape).width.size ≤ 1 + shape.length + (family shape).depth.size +
    (family shape).width.size + 1
  omega

/-- A padded family and fixed machine fit the budget with any required minimum exponent. -/
theorem paddedDirectoryMachines_exists_room {family : List Bool → LayerSchedule}
    (h : LayerDirectory family) (extraPower : ℕ) :
    ∃ (power : ℕ) (m : PaddedDirectoryMachines h power) (constant : ℕ),
      extraPower ≤ power ∧ 0 < constant ∧
      ∀ shape, m.Budget shape (constant * paddedDirectorySpace family power shape) := by
  classical
  let original := registerTransform h.answer_mem_FP
  obtain ⟨callbackFactor, callbackDegree, _, callbackTime⟩ :=
    registerPolynomial_bound original.timeBound 4
  obtain ⟨flag, flagFactor, _, flagTime⟩ := arithmeticFlagTransform
  obtain ⟨block, blockFit⟩ := arithmeticFields_tapeBudget (paddedDirectoryField h)
  have fieldBudget (i : Fin 5) := registerPolynomial_bound (paddedDirectoryField h
    i).writer.timeBound 4
  choose fieldFactor fieldDegree fieldPos fieldTime using fieldBudget
  let factor := Finset.univ.sup fieldFactor
  let fieldPower := max callbackDegree (Finset.univ.sup fieldDegree)
  let power := max extraPower fieldPower
  obtain ⟨expansion, _, exponentCost⟩ := paddedDirectoryExponentField_budget power
  let m : PaddedDirectoryMachines h power := ⟨block, blockFit, ⟨original, flag⟩⟩
  let constant := 192 + expansion + (2 * flagFactor + 1) + (2 * factor + 20) + callbackFactor + 20
  refine ⟨power, m, constant, le_max_left _ _, by unfold constant; omega, fun shape => ?_⟩
  let base := directoryPaddingBase family shape
  let exponent := base ^ (power + 1)
  let space := paddedDirectorySpace family power shape
  let cap := constant * space
  have basePos : 0 < base := directoryPaddingBase_pos family shape
  have exponentSpace : exponent + 1 ≤ space := directoryPaddingPower_le_space family power shape
  have spacePos : 0 < space := by omega
  have baseExponent : base ≤ exponent := by
    unfold exponent
    rw [pow_succ']
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos basePos)
  have baseSpace : base + 1 ≤ space := by omega
  have shapeBase : shape.length ≤ base := by
    unfold base directoryPaddingBase ParallelBitCircuit.addressSpace
    omega
  have padBound (n : ℕ) (h : n ≤ constant) : n * space ≤ cap := Nat.mul_le_mul_right _ h
  have usePower (degree : ℕ) (bound : degree ≤ power) : base ^ degree ≤ space :=
    (Nat.pow_le_pow_right basePos (by omega : degree ≤ power + 1)).trans (by omega)
  have count (i : Fin 5) : fieldFactor i ≤ factor := Finset.le_sup (Finset.mem_univ i)
  have degree (i : Fin 5) : fieldDegree i ≤ power :=
    (Finset.le_sup (Finset.mem_univ i) : fieldDegree i ≤ Finset.univ.sup fieldDegree).trans
      ((le_max_right _ _ : Finset.univ.sup fieldDegree ≤ fieldPower).trans (le_max_right _ _))
  refine ⟨?_, ?_, ?_, padBound 192 (by unfold constant; omega), ?_, ?_⟩
  · intro i
    change (paddedDirectoryField h i).cost shape cap
    have step := fieldTime i base basePos shape.length (by omega)
    have elapsed := step.trans (Nat.mul_le_mul (count i) (usePower _ (degree i)))
    have length := (paddedDirectoryField h i).writer.computes.output_length_le shape
    have headroom := padBound (2 * factor + 20) (by unfold constant; omega)
    rw [Nat.add_mul, Nat.mul_assoc] at headroom
    refine ⟨by omega, by omega, fun active => ?_⟩
    have number := paddedField_clock_value h i shape active
    change Nat.fromBitsLE ((paddedDirectoryField h i).compute shape) ≤ base at number
    omega
  · obtain ⟨length, compute, expand⟩ := exponentCost base basePos
    have lift := (Nat.mul_le_mul_left expansion exponentSpace).trans
      (padBound expansion (by unfold constant; omega))
    exact ⟨length.trans lift, compute.trans lift, fun active => (expand active).trans lift⟩
  · have prefixLen := directoryDimensionsPrefix_length family shape
    change (directoryDimensionsPrefix (family shape)).length ≤ 6 * base at prefixLen
    have fit := padBound 20 (by unfold constant; omega)
    change (directoryDimensionsPrefix (family shape)).length + exponent + 3 ≤ cap
    omega
  · intro n length
    change 1 + flag.timeBound.eval n ≤ cap
    rw [flagTime]
    have step : n + 1 ≤ 2 * space := by omega
    have narrow := Nat.mul_le_mul_left flagFactor step
    have room := padBound (2 * flagFactor + 1) (by unfold constant; omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at room
    rw [← Nat.mul_assoc, Nat.mul_comm flagFactor 2, Nat.mul_assoc] at narrow
    omega
  · intro n length
    change n + 2 ≤ cap ∧ 1 + original.timeBound.eval n ≤ cap
    have small := callbackTime base basePos n length
    have cost := small.trans (Nat.mul_le_mul_left _ (usePower _ ((le_max_left _ _ : callbackDegree
      ≤ fieldPower).trans (le_max_right _ _))))
    have room := padBound (callbackFactor + 20) (by unfold constant; omega)
    rw [Nat.add_mul] at room
    omega

end RelativizedClasses
