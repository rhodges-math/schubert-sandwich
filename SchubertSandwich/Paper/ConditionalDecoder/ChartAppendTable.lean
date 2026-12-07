import SchubertSandwich.Paper.ConditionalDecoder.ChartAppendWires
import SchubertSandwich.Encodings.NaturalBits
import Mathlib.Data.List.OfFn

/-! # Appending two compact arithmetic tables -/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses LinearProgramming RealAlgebraicSets

/-- Retarget both operands of a gate using a polynomial-time context-specific map. -/
theorem retargetChartGateWord_withContext_mem_FP {C G W : List Bool → List Bool}
    (hc : C ∈ FP) (hg : G ∈ FP) (hw : W ∈ FP) :
    (fun x => retargetChartGateWord (fun w => W (pair (C x) w)) (G x)) ∈ FP := by
  have head := take_mem_FP hg (UnaryFn.const 3)
  have body := drop_mem_FP hg (UnaryFn.const 3)
  have a := mem_FP_comp (mem_FP_pair hc (mem_FP_comp body pairFst_mem_FP)) hw
  have b := mem_FP_comp (mem_FP_pair hc (mem_FP_comp body pairSnd_mem_FP)) hw
  exact FPPred.ite_mem_FP (FPPred.eqString head (constFn_mem_FP [false, false, false])) hg
    (Cobham.appendFn_mem_FP head (mem_FP_pair a b))

/-- Retarget a gate from the second table into the shared register enumeration. -/
def relocateChartGate (coords first : ℕ) (gate : List Bool) : List Bool :=
  retargetChartGateWord (appendChartWire coords first) gate

/-- The relocation works directly on binary counts. -/
theorem relocateChartGate_mem_FP {C O G : List Bool → List Bool}
    (hc : C ∈ FP) (ho : O ∈ FP) (hg : G ∈ FP) :
    (fun x => relocateChartGate (Nat.fromBitsLE (C x)) (Nat.fromBitsLE (O x)) (G x)) ∈ FP := by
  have hw := appendChartWire_mem_FP
    (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP
  apply mem_FP_of_eq (retargetChartGateWord_withContext_mem_FP (mem_FP_pair hc ho) hg hw)
  intro x
  simp [relocateChartGate, retargetChartGateWord]

/-- Extend the encoded gate count and relocate only the gates of the appended table. -/
def appendChartTable (coords : ℕ) (first second : List Bool) : List Bool :=
  let offset := (pairFst first).length
  let count := (pairFst second).length
  pair (List.replicate (offset + count) true)
    (pairSnd first ++ (List.range count).flatMap fun i => pair
      (relocateChartGate coords offset (bitstringListAt second i)) [])

/-- The table length is in unary and every relocation has polynomial cost in its address size. -/
theorem appendChartTable_mem_FP {C F G : List Bool → List Bool}
    (hc : C ∈ FP) (hf : F ∈ FP) (hg : G ∈ FP) :
    (fun x => appendChartTable (Nat.fromBitsLE (C x)) (F x) (G x)) ∈ FP := by
  have hoffset := UnaryFn.length (mem_FP_comp hf pairFst_mem_FP)
  have hcount := UnaryFn.length (mem_FP_comp hg pairFst_mem_FP)
  have hbefore := mem_FP_comp hf pairSnd_mem_FP
  have hgate := bitstringListAt_mem_FP (mem_FP_comp pairFst_mem_FP hg) (UnaryFn.length
    pairSnd_mem_FP)
  have hoff := hoffset.comp pairFst_mem_FP
  have hbits := mem_FP_of_eq (toBitsLE_mem_FP (natSize_unary hoff) hoff) fun z =>
    Nat.toBitsLE_size _
  have hnew := relocateChartGate_mem_FP (mem_FP_comp pairFst_mem_FP hc) hbits hgate
  have hrecords := flatMap_range_mem_FP'
    (e := fun x i => pair (relocateChartGate (Nat.fromBitsLE (C x)) ((pairFst (F x)).length)
      (bitstringListAt (G x) i)) []) hcount (by
        simpa only [Function.comp_apply, Nat.fromBitsLE_bits] using
          mem_FP_pair hnew (constFn_mem_FP []))
  refine mem_FP_of_eq (mem_FP_pair (hoffset.add hcount).mem_FP (Cobham.appendFn_mem_FP
    hbefore hrecords))
    fun x => ?_
  rfl

end Sandwich
