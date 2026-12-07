import SchubertSandwich.AlgebraicAlgorithms.Neff.RealRoots.Indexed
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.BroadcastRecordReadout

/-! # A uniform circuit for the magnitude of the selected endpoint approximant -/

namespace Sandwich

open Complexity RelativizedClasses

/-- The parameters for the combined circuit are the Neff shape and the selected root index. -/
def endpointRootCircuitShape (data : RootApproximationData) (index : Fin data.degree) :
    List Bool :=
  pair data.shape index.val.bits

private abbrev coefficientBits (shape : List Bool) : ℕ :=
  Nat.fromBitsLE (pairFst (pairSnd (pairFst shape)))

private abbrev precision (shape : List Bool) : ℕ :=
  Nat.fromBitsLE (pairSnd (pairSnd (pairFst shape)))

/-- The number of magnitude bits of one output numerator. -/
abbrev endpointRootMagnitudeBits (shape : List Bool) : ℕ :=
  coefficientBits shape + precision shape + 5

/-- Output port `address` copies the magnitude bit of place `address` of the real numerator of
the selected root. -/
def endpointMagnitudeRoute (magnitudeBits root address : ℕ) : AddressedGate :=
  .copy (2 * root * (magnitudeBits + 1) + 1 + address)

/-- The routing layer is computed from three compact binary addresses. -/
theorem endpointMagnitudeRoute_directory {M R I : List Bool → ℕ}
    (hm : DirectoryNat M) (hr : DirectoryNat R) (hi : DirectoryNat I) :
    DirectoryGate (fun x => endpointMagnitudeRoute (M x) (R x) (I x)) :=
  .copy (((((DirectoryNat.constant 2).mul hr).mul (hm.add (.constant 1))).add
    (.constant 1)).add hi)

/-- The real numerator of the selected root is routed to the output, one magnitude bit per port. -/
def endpointRootSchedule (root : NeffRealRootCircuit) (shape : List Bool) : LayerSchedule :=
  (root.schedule (pairFst shape)).routeInto (bitSource (endpointRootMagnitudeBits shape))
    (endpointMagnitudeRoute (endpointRootMagnitudeBits shape) (Nat.fromBitsLE (pairSnd shape)))

/-- Every gate of the composed circuit is accessible from its compact address. -/
theorem endpointRootSchedule_directory (root : NeffRealRootCircuit) :
    LayerDirectory (endpointRootSchedule root) := by
  have hp : DirectoryNat precision := .read
    (mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP)
  have hc : DirectoryNat coefficientBits := .read
    (mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairFst_mem_FP)
  have hm : DirectoryNat endpointRootMagnitudeBits := (hc.add hp).add (.constant 5)
  have hr : DirectoryNat (fun x => Nat.fromBitsLE (pairSnd x)) := .read pairSnd_mem_FP
  have source : LayerDirectory (fun x => root.schedule (pairFst x)) :=
    ⟨root.gateDirectory.literalCount.comp pairFst_mem_FP,
      root.gateDirectory.resultCount.comp pairFst_mem_FP,
      root.gateDirectory.depth.comp pairFst_mem_FP, root.gateDirectory.width.comp pairFst_mem_FP,
      fun hf hl hi => root.gateDirectory.router (mem_FP_comp hf pairFst_mem_FP) hl hi⟩
  exact source.routeInto (LayerDirectory.source hm)
    (fun hf _ hi => endpointMagnitudeRoute_directory (hm.comp hf) (hr.comp hf) hi)

/-- The routing layer does not change the input coefficient tape. -/
theorem endpointRootSchedule_inputFit (root : NeffRealRootCircuit) (data : RootApproximationData)
    (index : Fin data.degree) :
    (endpointRootSchedule root (endpointRootCircuitShape data index)).literalCount =
      data.literals.length := by
  change (root.schedule (pairFst (pair data.shape index.val.bits))).literalCount = _
  rw [pairFst_pair]
  exact root.inputFit data

private theorem neffRealMagnitude (root : NeffRealRootCircuit) (data : RootApproximationData)
    (index : Fin data.degree) (i : ℕ) (hi : i < data.numeratorBits) :
    let source := root.schedule data.shape
    let inputs := data.circuitInputs source.circuit (root.inputFit data)
    source.contents inputs source.depth (2 * index.val * (data.numeratorBits + 1) + 1 + i) =
      (data.neffRealNumerators index).1.natAbs.testBit i := by
  let bit : Fin (data.numeratorBits + 1) := ⟨i + 1, Nat.succ_lt_succ hi⟩
  have address : data.bitIndex index false bit =
      2 * index.val * (data.numeratorBits + 1) + 1 + i := by
    simp only [RootApproximationData.bitIndex, Bool.toNat_false, Nat.add_zero, bit]
    omega
  have h := root.evaluates data index false bit
  rw [LayerSchedule.eval_eq_contents] at h
  change _ = (data.neffRealNumerators index).1.natAbs.testBit i at h
  simpa only [address] using h

private theorem endpointRootSchedule_canonical (root : NeffRealRootCircuit)
    (data : RootApproximationData) (index : Fin data.degree) :
    endpointRootSchedule root (endpointRootCircuitShape data index) =
      (root.schedule data.shape).routeInto (bitSource data.numeratorBits)
        (endpointMagnitudeRoute data.numeratorBits index.val) := by
  unfold endpointRootSchedule endpointRootCircuitShape
  simp only [endpointRootMagnitudeBits, precision, coefficientBits,
    RootApproximationData.shape, RootApproximationData.numeratorBits, pairFst_pair,
    pairSnd_pair, Nat.fromBitsLE_bits]

/-- The output has one port per magnitude bit. -/
theorem endpointRootSchedule_resultCount (root : NeffRealRootCircuit)
    (data : RootApproximationData) (index : Fin data.degree) :
    (endpointRootSchedule root (endpointRootCircuitShape data index)).resultCount =
      data.numeratorBits := by
  rw [endpointRootSchedule_canonical]

/-- Transport a magnitude bit address to the corresponding circuit output port. -/
def endpointRootSchedulePort (root : NeffRealRootCircuit) (data : RootApproximationData)
    (index : Fin data.degree) (j : Fin data.numeratorBits) :
    Fin (endpointRootSchedule root (endpointRootCircuitShape data index)).circuit.resultCount :=
  ⟨j.val, by
    change j.val < (endpointRootSchedule root (endpointRootCircuitShape data index)).resultCount
    rw [endpointRootSchedule_resultCount]
    exact j.isLt⟩

/-- At the selected root, the circuit reads the magnitude of the real numerator. -/
theorem endpointRootSchedule_eval (root : NeffRealRootCircuit) (data : RootApproximationData)
    (index : Fin data.degree) (j : Fin data.numeratorBits) :
    let shape := endpointRootCircuitShape data index
    let circuit := (endpointRootSchedule root shape).circuit
    circuit.eval (data.circuitInputs circuit (endpointRootSchedule_inputFit root data index))
      (endpointRootSchedulePort root data index j) =
      (data.neffRealNumerators index).1.natAbs.testBit j.val := by
  let n := data.numeratorBits
  let source := root.schedule data.shape
  let inputs := data.circuitInputs source.circuit (root.inputFit data)
  let route := endpointMagnitudeRoute n index.val
  have hroute : (fun i : Fin (bitSource n).literalCount =>
      (route i.val).eval (source.contents inputs source.depth)) =
      fun i : Fin n => (data.neffRealNumerators index).1.natAbs.testBit i.val := by
    funext i
    exact neffRealMagnitude root data index i.val i.isLt
  have h : (source.routeInto (bitSource n) route).circuit.eval inputs ⟨j.val, j.isLt⟩ =
      (data.neffRealNumerators index).1.natAbs.testBit j.val := by
    rw [LayerSchedule.eval_routeInto route inputs _ hroute, LayerSchedule.eval_eq_contents]
    exact bitSource_contents _ j
  intro shape circuit
  have hs := endpointRootSchedule_canonical root data index
  refine (show ∀ (s : LayerSchedule), s = endpointRootSchedule root shape →
      ∀ (fit : s.literalCount = data.literals.length) (bound : j.val < s.resultCount),
        s.circuit.eval (data.circuitInputs s.circuit fit) ⟨j.val, bound⟩ = _
    from ?_) _ rfl _ _
  intro s eq fit bound
  have eq' : s = _ := eq.trans hs
  clear eq
  subst s
  exact h

end Sandwich
