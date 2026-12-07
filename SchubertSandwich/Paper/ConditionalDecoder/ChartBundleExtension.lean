import SchubertSandwich.Paper.ConditionalDecoder.WireTableBundle

/-! # Append one exact expression bundle that reads the earlier saved wires -/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses

/-- Compose two arithmetic tables and publish just the new expression wires. -/
def extendChartWireTable (coordinates : ℕ) (base extension : List Bool) : List Bool :=
  let program := pairFst base
  let count := (pairFst program).length
  pair (appendChartTable coordinates program (pairFst extension))
    (mapBitstringTable (fun _ => appendChartWire coordinates count) (pairSnd extension))

/-- The extension copies the short table and translates each new output's two address fields. -/
theorem extendChartWireTable_mem_FP {C F G : List Bool → List Bool}
    (hc : C ∈ FP) (hf : F ∈ FP) (hg : G ∈ FP) :
    (fun x => extendChartWireTable (Nat.fromBitsLE (C x)) (F x) (G x)) ∈ FP := by
  have base := mem_FP_comp hf pairFst_mem_FP
  have extension := mem_FP_comp hg pairFst_mem_FP
  have hcount := UnaryFn.length (mem_FP_comp (mem_FP_comp pairFst_mem_FP base) pairFst_mem_FP)
  have hentry := appendChartWire_mem_FP (mem_FP_comp pairFst_mem_FP hc) (bits_mem_FP hcount)
    (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP)
  have hout := mapBitstringTable_mem_FP
    (entry := fun x _ => appendChartWire (Nat.fromBitsLE (C x)) (pairFst (pairFst (F x))).length)
    (mem_FP_comp hg pairSnd_mem_FP) (by simpa only [Function.comp_apply, Nat.fromBitsLE_bits]
      using hentry)
  exact mem_FP_pair (appendChartTable_mem_FP hc base extension) hout

/-- Input and gate output pointers are relocated exactly as in `nextOrdered`. -/
theorem extendChartWireTable_spec {ι κ γ : Type*} {n m : ℕ} (p : LabelledWires ι κ)
    (oldOrder : κ ≃ Fin n) (order : γ ≃ Fin m) (index : ι → ℕ) (coordinates : ℕ)
    (hindex : ∀ i, index i < coordinates) (lits : RationalProgramLiterals p.program)
    (es : γ → RationalWireExpr (ι ⊕ Fin p.program.size)) :
    let rest := WireBundle.compile (es ∘ order.symm)
    let extension : LabelledWires (ι ⊕ Fin p.program.size) γ := ⟨rest.program, rest.output ∘ order⟩
    extendChartWireTable coordinates (chartWireTable p oldOrder index lits)
      (chartWireTable extension order (chartSegmentCoordinate coordinates index)
        (WireBundle.compileLiterals (es ∘ order.symm))) =
      chartWireTable (p.nextOrdered order es) order index (LabelledWires.nextOrderedLiterals order
        p es lits) := by
  dsimp only
  let rest := WireBundle.compile (es ∘ order.symm)
  let next := WireBundle.compileLiterals (es ∘ order.symm)
  let index' : ι ⊕ Fin p.program.size → ℕ := chartSegmentCoordinate coordinates index
  unfold extendChartWireTable chartWireTable
  simp only [pairFst_pair, pairSnd_pair, chartProgramWord_count, Function.comp_apply,
    Equiv.apply_symm_apply]
  change pair (appendChartTable coordinates (chartProgramWord index lits) (chartProgramWord
    index' next))
    (mapBitstringTable (fun _ => appendChartWire coordinates p.program.size)
      (bitstringListCode (List.ofFn fun i => indexedChartWire index' (rest.output i)))) = _
  rw [appendChartTable_spec index coordinates hindex lits next]
  apply congrArg (pair (chartProgramWord index (lits.append next)))
  rw [mapBitstringTable_spec]
  apply congrArg bitstringListCode
  simp only [LabelledWires.nextOrdered, Function.comp_apply, Equiv.apply_symm_apply]
  let out (i : Fin m) := indexedChartWire index (p.program.expressionWire (es ∘ order.symm) i)
  change (List.ofFn (fun i => indexedChartWire index' (rest.output i))).mapIdx
    (fun _ => appendChartWire coordinates p.program.size) = List.ofFn out
  apply List.ext_getElem
  · simp
  · intro j hj _
    rw [List.getElem_mapIdx, List.getElem_ofFn, List.getElem_ofFn]
    let i : Fin m := ⟨j, by simpa using hj⟩
    change appendChartWire coordinates p.program.size (indexedChartWire index' (rest.output i)) =
      out i
    rw [appendChartWire_spec index hindex]
    unfold out TargetRationalProgram.expressionWire
    rcases rest.output i with (w | g) | g <;> rfl

end Sandwich
