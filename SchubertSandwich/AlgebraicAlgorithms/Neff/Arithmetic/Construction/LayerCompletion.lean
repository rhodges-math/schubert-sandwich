import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.CircuitReadout
import SchubertSandwich.RelativizedClasses.Lengths

/-! # Extract the indexed workspace bound from the circuit directory and unary depth -/

namespace RelativizedClasses

open Complexity

/-- A polynomial depth certificate and the bit lengths of the directory's
dimensions supply a unary polynomial workspace bound. -/
theorem LayerDirectory.workspace_unary {family : List Bool → LayerSchedule} (h : LayerDirectory
    family)
    (hdepth : UnaryFn (fun x => (family x).depth)) :
    UnaryFn (fun x => readoutWorkspaceScale (family x).circuit x) := by
  let prefixLength := (UnaryFn.const 1).add (UnaryFn.length id_mem_FP)
  let address := (prefixLength.add h.depth.size_unary).add h.width.size_unary
  exact ((hdepth.add (UnaryFn.const 1)).mul address)

private theorem layerWorkspace_parameter_bound {family : List Bool → LayerSchedule}
    (h : LayerDirectory family)
    (hdepth : UnaryFn (fun x => (family x).depth)) :
    ∃ coefficient power : ℕ, 0 < coefficient ∧
      ∀ input : RootApproximationData,
        readoutWorkspaceScale (family input.shape).circuit input.shape ≤ coefficient *
          input.parameterSize ^ power := by
  obtain ⟨p, hp⟩ := unaryFn_polynomial_bound (h.workspace_unary hdepth)
  obtain ⟨coefficient, power, positive, bound⟩ := registerPolynomial_bound p 4
  refine ⟨coefficient, power, positive, fun input => ?_⟩
  have hpos : 1 ≤ input.parameterSize := by
    unfold RootApproximationData.parameterSize
    omega
  exact (hp input.shape).trans (bound input.parameterSize hpos input.shape.length
    input.shape_length_le)

/-- A uniform circuit for the ordered approximation list with polynomial address and depth costs. -/
structure NeffRootCircuit where
  /-- The circuit is selected by the degree, coefficient width, and requested precision. -/
  schedule : List Bool → LayerSchedule
  /-- The binary description of the layers can be produced from compact gate addresses. -/
  gateDirectory : LayerDirectory schedule
  /-- The constant in the polynomial resource bound. -/
  coefficient : ℕ
  /-- The exponent in the polynomial resource bound. -/
  power : ℕ
  /-- The resource coefficient is positive. -/
  positive : 0 < coefficient
  /-- The dense coefficient stream fills the input wires. -/
  inputFit : ∀ input : RootApproximationData, (schedule input.shape).literalCount =
    input.literals.length
  /-- The output has one signed dyadic pair per complex root. -/
  outputFit : ∀ input : RootApproximationData, (schedule input.shape).resultCount = input.resultBits
  /-- Depth times address length is polynomial in the binary parameter lengths. -/
  cost : ∀ input : RootApproximationData, readoutWorkspaceScale (schedule input.shape).circuit
    input.shape ≤ coefficient * input.parameterSize ^ power
  /-- Each output bit belongs to the same ordered list of approximants. -/
  evaluates : ∀ (input : RootApproximationData) (i : Fin input.degree) (imag : Bool)
      (bit : Fin (input.numeratorBits + 1)),
    (schedule input.shape).circuit.eval (input.circuitInputs _ (inputFit input))
      ⟨input.bitIndex i imag bit, by
        change input.bitIndex i imag bit < (schedule input.shape).resultCount
        rw [outputFit]
        exact input.bitIndex_lt i imag bit⟩ =
      (input.neffNumerators i).bit imag bit.val

/-- The Boolean circuit specified by Neff's schedule. -/
abbrev NeffRootCircuit.family (root : NeffRootCircuit) : ParallelBitFamily :=
  fun shape => (root.schedule shape).circuit

/-- Each gate description uses polynomial space in its compact address. -/
theorem NeffRootCircuit.directory (root : NeffRootCircuit) : PolynomialSpaceUniform root.family :=
  polynomialSpaceUniform_of_directoryFP _ root.gateDirectory.answer_mem_FP

/-- The depth and the binary length of the gate count separately satisfy the resource bound. -/
theorem NeffRootCircuit.resources (root : NeffRootCircuit) (input : RootApproximationData) :
    let c := root.family input.shape
    max c.depth ((c.depth + 1) * c.width).size ≤
      root.coefficient * input.parameterSize ^ root.power := by
  intro c
  let address := c.addressSpace input.shape.length
  have hpos : 0 < address := by simp [address, ParallelBitCircuit.addressSpace]
  have hdepth : c.depth ≤ (c.depth + 1) * address := by
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpos)
  have hgateCount : (c.depth + 1) * c.width < 2 ^ (c.depth.size + c.width.size) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_size_self _))
      (Nat.lt_size_self _) (Nat.two_pow_pos _)
  have hcount : ((c.depth + 1) * c.width).size ≤ (c.depth + 1) * address := by
    apply ((Nat.size_le.mpr hgateCount).trans ?_)
    exact (show c.depth.size + c.width.size ≤ address by
      unfold address ParallelBitCircuit.addressSpace
      omega).trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  exact (max_le hdepth hcount).trans (root.cost input)

/-- Apply indexed parallel-to-space simulation to the certified family. -/
theorem NeffRootCircuit.indexed (root : NeffRootCircuit) : NeffIndexedRootApproximation :=
  neffIndexedRootApproximation_of_family root.family root.directory root.coefficient root.power
    root.positive root.inputFit root.outputFit root.cost root.evaluates

/-- Unary depth and the certified gate directory bound the circuit resources. -/
theorem LayerDirectory.neffRootCircuit_of_unaryDepth {family : List Bool → LayerSchedule}
    (h : LayerDirectory family) (hdepth : UnaryFn (fun x => (family x).depth))
    (inputFit : ∀ input : RootApproximationData, (family input.shape).literalCount
      = input.literals.length)
    (outputFit : ∀ input : RootApproximationData, (family input.shape).resultCount
      = input.resultBits)
    (evaluates : ∀ (input : RootApproximationData) (i : Fin input.degree) (imag : Bool)
      (bit : Fin (input.numeratorBits + 1)),
      (family input.shape).circuit.eval (input.circuitInputs _ (inputFit input))
        ⟨input.bitIndex i imag bit, by
          change input.bitIndex i imag bit < (family input.shape).resultCount
          rw [outputFit]
          exact input.bitIndex_lt i imag bit⟩ =
        (input.neffNumerators i).bit imag bit.val) : Nonempty NeffRootCircuit := by
  obtain ⟨coefficient, power, positive, cost⟩ := layerWorkspace_parameter_bound h hdepth
  exact ⟨⟨_, h, coefficient, power, positive, inputFit, outputFit, cost, evaluates⟩⟩

end RelativizedClasses
