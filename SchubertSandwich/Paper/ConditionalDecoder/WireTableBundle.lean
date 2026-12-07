import SchubertSandwich.Paper.ConditionalDecoder.ChartAppendTableSpec
import SchubertSandwich.Encodings.BitstringTableTransform
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Join two rational programs while preserving their labelled outputs -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming RealAlgebraicSets

/-- The arithmetic table is followed by the ordered list of labelled output wires. -/
def chartWireTable {ι κ : Type*} {m : ℕ} (p : LabelledWires ι κ) (order : κ ≃ Fin m)
    (index : ι → ℕ) (lits : RationalProgramLiterals p.program) : List Bool :=
  pair (chartProgramWord index lits)
    (bitstringListCode (List.ofFn fun i => indexedChartWire index (p.output (order.symm i))))

/-- The code retains the designated output at every specified label. -/
theorem chartWireTable_read {ι κ : Type*} {m : ℕ} (p : LabelledWires ι κ) (order : κ ≃ Fin m)
    (index : ι → ℕ) (lits : RationalProgramLiterals p.program) (i : κ) :
    bitstringListAt (pairSnd (chartWireTable p order index lits)) (order i).val =
      indexedChartWire index (p.output i) := by
  unfold chartWireTable
  rw [pairSnd_pair, bitstringListAt_getElem, List.getElem_ofFn]
  · simp
  · simp

/-- A renamed input list has the same arithmetic table when coordinate codes agree. -/
theorem chartProgramWord_rename {ι κ : Type*} {p : TargetRationalProgram ι}
    (lits : RationalProgramLiterals p) (source : ι → ℕ) (target : κ → ℕ) (f : ι → κ)
    (hindex : ∀ i, target (f i) = source i) :
    chartProgramWord target (lits.renameVariables f) = chartProgramWord source lits := by
  unfold chartProgramWord
  congr 1
  apply congrArg List.ofFn
  funext i
  change chartArithmeticGateWord target (lits.literal i) (mapArithmeticGate (Sum.map f id)
    (p.gate i)) =
    chartArithmeticGateWord source (lits.literal i) (p.gate i)
  have hw (w : ι ⊕ Fin i.val) :
      indexedChartWire target (Sum.map f id w) = indexedChartWire source w := by
    cases w <;> simp [indexedChartWire, hindex]
  cases p.gate i <;> simp [mapArithmeticGate, chartArithmeticGateWord, hw]

/-- Append a chart program and relocate its labelled outputs after the original program. -/
def mergeChartWireTables (coordinates : ℕ) (first second : List Bool) : List Bool :=
  let firstProg := pairFst first
  let offset := (pairFst firstProg).length
  let outputs := mapBitstringTable (fun _ => shiftChartGateWire offset) (pairSnd second)
  pair (appendChartTable coordinates firstProg (pairFst second))
    (joinBitstringTables (pairSnd first) outputs)

/-- Merging arithmetic and output tables performs only local relocations of short words. -/
theorem mergeChartWireTables_mem_FP {C F G : List Bool → List Bool}
    (hc : C ∈ FP) (hf : F ∈ FP) (hg : G ∈ FP) :
    (fun x => mergeChartWireTables (Nat.fromBitsLE (C x)) (F x) (G x)) ∈ FP := by
  have first := mem_FP_comp hf pairFst_mem_FP
  have second := mem_FP_comp hg pairFst_mem_FP
  have offset := UnaryFn.length (mem_FP_comp (mem_FP_comp pairFst_mem_FP first) pairFst_mem_FP)
  have hOut := shiftChartGateWire_mem_FP (bits_mem_FP offset) (mem_FP_comp pairSnd_mem_FP
    pairSnd_mem_FP)
  have hOut' : (fun x => shiftChartGateWire ((pairFst (pairFst (F (pairFst x)))).length)
    (pairSnd (pairSnd x))) ∈ FP := by
    simpa only [Nat.fromBitsLE_bits, Function.comp_apply] using hOut
  have outputs := mapBitstringTable_mem_FP
    (entry := fun x _ => shiftChartGateWire ((pairFst (pairFst (F x))).length))
    (mem_FP_comp hg pairSnd_mem_FP) hOut'
  exact mem_FP_pair (appendChartTable_mem_FP hc first second)
    (joinBitstringTables_mem_FP (mem_FP_comp hf pairSnd_mem_FP) outputs)

/-- The merged compact wire table is the code of the merged labelled program. -/
theorem mergeChartWireTables_spec {ι κ γ : Type*} {m n : ℕ}
    (p : LabelledWires ι κ) (q : LabelledWires ι γ) (a : κ ≃ Fin m) (b : γ ≃ Fin n)
    (index : ι → ℕ) (coords : ℕ) (hindex : ∀ i, index i < coords)
    (first : RationalProgramLiterals p.program) (second : RationalProgramLiterals q.program) :
    mergeChartWireTables coords (chartWireTable p a index first) (chartWireTable q b index second) =
      chartWireTable (p.merge q) ((a.sumCongr b).trans finSumFinEquiv) index (p.mergeLiterals q
        first second) := by
  unfold mergeChartWireTables chartWireTable
  simp only [pairFst_pair, pairSnd_pair, chartProgramWord_count]
  congr 1
  · let relabel : ι → ι ⊕ Fin p.program.size := Sum.inl
    rw [← chartProgramWord_rename second index (chartSegmentCoordinate coords index) relabel
      (fun _ => rfl)]
    exact appendChartTable_spec index coords hindex first _
  · rw [mapBitstringTable_spec, joinBitstringTables_spec]
    apply congrArg bitstringListCode
    let labelOrder := (a.sumCongr b).trans finSumFinEquiv
    let combined (i : Fin (m + n)) := indexedChartWire index ((p.merge q).output
      (labelOrder.symm i))
    let left (i : Fin m) := indexedChartWire index (p.output (a.symm i))
    let right (i : Fin n) := indexedChartWire index (q.output (b.symm i))
    change List.ofFn left ++ (List.ofFn right).mapIdx (fun _ => shiftChartGateWire p.program.size) =
      List.ofFn combined
    rw [List.ofFn_add]
    have firstEq (i : Fin m) : combined (i.castAdd n) = left i := by
      have hlabel : labelOrder.symm (i.castAdd n) = Sum.inl (a.symm i) := by
        apply labelOrder.injective
        simp [labelOrder, finSumFinEquiv]
      simp only [combined, hlabel, left, LabelledWires.merge, Sum.elim_inl, Function.comp_apply]
      cases p.output (a.symm i) <;> rfl
    have lastEq (i : Fin n) : combined (i.natAdd m) = shiftChartGateWire p.program.size
      (right i) := by
      have hlabel : labelOrder.symm (i.natAdd m) = Sum.inr (b.symm i) := by
        apply labelOrder.injective
        simp [labelOrder, finSumFinEquiv]
      simp only [combined, hlabel, right, LabelledWires.merge, Sum.elim_inr, Function.comp_apply,
        shiftChartGateWire_spec]
      rfl
    congr 1
    · exact congrArg List.ofFn (funext fun i => (firstEq i).symm)
    · apply List.ext_getElem
      · simp
      · intro j hj _
        rw [List.getElem_mapIdx, List.getElem_ofFn, List.getElem_ofFn]
        have hj' : j < n := by simpa using hj
        exact (lastEq ⟨j, hj'⟩).symm

end Sandwich
