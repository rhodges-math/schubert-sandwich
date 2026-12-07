import SchubertSandwich.Paper.ConditionalDecoder.PacketSlabGeometry
import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabReadback

/-! # Recover the physical slab's paper-form circuit and exact serialized data -/

noncomputable section

namespace Sandwich

open Complexity Encodings PolynomialSystems Schubert.FinPermutation TangentSweep

local notation "d[" n "]" => (2 * (n * n))

attribute [local irreducible] inputDimension inputPermutation chartPacketTypedPrimal
  chartPacketTypedLiterals buildOrdered targetMachineChartSource targetMachineGraph
  targetMachineGateTable

private theorem slabReadback_of_graph {ι : Type*} [DecidableEq ι] {d f L : ℕ}
    (source : List Bool) (w : LabelledWires ι (Fin d)) (l : RationalProgramLiterals w.program)
    (order : ι ≃ Fin f) (lo : ι → ℤ) (ptr : Fin d → Fin w.program.size)
    (hptr : ∀ i, w.output i = Sum.inr (ptr i))
    (Dout : Fin d → ι → Fin (buildOrdered l order w.program.size le_rfl).sweep.program.size)
    (hDout : ∀ i j, (buildOrdered l order w.program.size le_rfl).sweep.derivative (ptr i) j =
      Sum.inr (Dout i j)) (m : Fin d → Fin (targetRadiusExponent d L + 1))
    (hGraph : targetMachineGraph source = typedChartGraph w l order (Equiv.refl (Fin d)))
    (dimCorrect : targetMachineDimension source = d)
    (lengthCorrect : Nat.fromBitsLE (targetMachineLengthWord source) = L)
    (freeCorrect : chartPacketFreeCount (targetMachineChartSource source) = f)
    (lowerCorrect : ∀ j, lo j =
      if decide (targetSlabLowerNegative (targetMachineChartSource source) (order j).val)
      then -1 else 0)
    (binCorrect : ∀ i : Fin d, Nat.fromBitsLE (targetMachineBinAt source i.val) = (m i).val) :
    let S := buildOrdered l order w.program.size le_rfl
    TargetSlabReadback source S.sweep.program order S.literals lo
      (fun i => S.sweep.original (ptr i)) Dout m := by
  let S := buildOrdered l order w.program.size le_rfl
  let outputs := Equiv.refl (Fin d)
  have hGates : targetMachineGateTable source =
      chartProgramWord (fun j => (order j).val) S.literals := by
    unfold targetMachineGateTable
    rw [hGraph, typedChartGraph_gates]
  refine ⟨dimCorrect, lengthCorrect, freeCorrect, ?_, ?_, lowerCorrect, ?_, ?_, binCorrect⟩
  · rw [hGates, chartProgramWord_count]
  · intro i
    rw [hGates]
    exact chartGateAtAddress_spec _ _ i
  · intro i
    unfold targetMachineOutputGate targetMachineGateTable
    rw [hGraph]
    exact typedChartGraph_output w l order outputs i (ptr i) (hptr i)
  · intro i j
    unfold targetMachineDerivativeGate targetMachineGateTable
    rw [hGraph]
    exact typedChartGraph_derivative w l order outputs i (ptr i) (hptr i) j (Dout i j) (hDout i j)

/-- A validated triple and its signed chart determine the value, derivative and gate readbacks. -/
theorem targetChartReadback_exists (z : List Bool)
    (hz : ValidPermutationTriple z) (balanced : inputIsBalanced z) (hn : 1 ≤ inputDimension z)
    (c : TargetChart (inputDimension z)) :
    let u := inputPermutation 0 z hz
    let v := inputPermutation 1 z hz
    let w := inputPermutation 2 z hz
    let hb := (inputIsBalanced_iff z hz).mp balanced
    ∃ (p : TargetRationalProgram c.Free) (lits : RationalProgramLiterals p)
      (out : Fin d[inputDimension z] → Fin p.size)
      (Dout : Fin d[inputDimension z] → c.Free → Fin p.size),
      p.size ≤ (1 + 8 * c.freeCount) * (512 * (inputDimension z + 1) ^ 5) ∧
      p.Valid Set.univ 4 ∧
      TargetSlabProgramRep p (fun j => (compiledChartLower c j : ℝ)) (c.map u v w hb) out Dout ∧
      ∀ {L : ℕ} (source : List Bool)
        (m : Fin d[inputDimension z] → Fin (targetRadiusExponent d[inputDimension z] L + 1)),
        targetMachineChartSource source = chartSourcePacket z c →
        targetMachineDimension source = d[inputDimension z] →
        Nat.fromBitsLE (targetMachineLengthWord source) = L →
        (∀ i : Fin d[inputDimension z], Nat.fromBitsLE (targetMachineBinAt source i.val) =
          (m i).val) →
        TargetSlabReadback source p c.freeOrder lits (compiledChartLower c) out Dout m := by
  let w := chartPacketTypedPrimal z hz balanced hn c
  let l := chartPacketTypedLiterals z hz balanced hn c
  let order := c.freeOrder
  let outputs := Equiv.refl (Fin d[inputDimension z])
  let S := buildOrdered l order w.program.size le_rfl
  have primalValid : w.program.Valid Set.univ 4 := chartPacketTypedPrimal_valid z hz balanced hn c
  have hpointer (i : Fin d[inputDimension z]) : ∃ j, w.output i = Sum.inr j := by
    unfold w chartPacketTypedPrimal
    exact orderedTargetWires_isGate (chartPacketIncidenceCircuit z hz balanced hn c false).wires
      (chartPacketIncidenceCircuit z hz balanced hn c true).wires i
  choose ptr hptr using hpointer
  let out := fun i => S.sweep.original (ptr i)
  have hD (i : Fin d[inputDimension z]) (j : c.Free) : ∃ k, S.sweep.derivative (ptr i) j
    = Sum.inr k :=
    buildOrdered_derivative_isGate l order w.program.size le_rfl (ptr i) j
  choose Dout hDout using hD
  have sz := buildOrdered_size_le l order w.program.size le_rfl
  have tangentValid := buildOrdered_valid l order w.program.size le_rfl primalValid
  refine ⟨S.sweep.program, S.literals, out, Dout, ?_, tangentValid, ?_, ?_⟩
  · have hsize : w.program.size ≤ 512 * (inputDimension z + 1) ^ 5 :=
      chartPacketTypedPrimal_size_le z hz balanced hn c
    refine sz.trans ?_
    calc
      _ = (1 + 8 * c.freeCount) * w.program.size := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsize
  · let f := c.map (inputPermutation 0 z hz) (inputPermutation 1 z hz) (inputPermutation 2 z hz)
      ((inputIsBalanced_iff z hz).mp balanced)
    have diff : Differentiable ℝ f := c.map_differentiable _ _ _ _
    exact typedChartGraph_rep w l order f (fun j => (compiledChartLower c j : ℝ)) ptr hptr
      out Dout (fun _ => rfl) hDout primalValid diff (chartPacketTypedPrimal_eval z hz
        balanced hn c)
  · intro L source m sourceCorrect dimCorrect lengthCorrect binCorrect
    have hFree : chartPacketFreeCount (targetMachineChartSource source) = c.freeCount := by
      rw [sourceCorrect, chartPacketFreeCount_source]
    have hGraph : targetMachineGraph source = typedChartGraph w l order outputs := by
      unfold targetMachineGraph
      rw [sourceCorrect]
      exact chartPacketDifferential_from_primal w l order outputs (chartSourcePacket z c)
        (chartPacketFreeCount_source z c) (chartPacketPrimal_spec z hz balanced hn c) primalValid
    refine slabReadback_of_graph source w l order (compiledChartLower c) ptr hptr Dout hDout m
      hGraph dimCorrect lengthCorrect hFree ?_ binCorrect
    intro j
    rw [sourceCorrect]
    exact compiledChartLower_spec z c j

end Sandwich
