import SchubertSandwich.Paper.ConditionalDecoder.WireTableBundle
import SchubertSandwich.Paper.ConditionalDecoder.ChartExpressionWords

/-! # Compile an ordered bundle by folding over its already compiled expressions -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming RealAlgebraicSets

/-- The empty family has no gates and no published output wires. -/
def emptyChartBundle : List Bool := pair (bitstringListCode []) (bitstringListCode [])

/-- Open a one-expression table as a one-entry labelled bundle. -/
def singletonChartBundle (entry : List Bool) : List Bool :=
  pair (pairFst entry) (bitstringListCode [pairSnd entry])

/-- The one-expression bundle needs one extra output delimiter. -/
theorem singletonChartBundle_mem_FP {Entry : List Bool → List Bool} (h : Entry ∈ FP) :
    (fun x => singletonChartBundle (Entry x)) ∈ FP := by
  have wire := mem_FP_comp h pairSnd_mem_FP
  have output := mem_FP_pair (constFn_mem_FP [true]) (mem_FP_pair wire (constFn_mem_FP []))
  refine mem_FP_of_eq (mem_FP_pair (mem_FP_comp h pairFst_mem_FP) output) fun x => ?_
  simp [singletonChartBundle, bitstringListCode, bitstringListBody]

/-- Prepend one compiled expression, relocating the following bundle's wires. -/
def prependChartBundle (coords : ℕ) (entry bundle : List Bool) : List Bool :=
  mergeChartWireTables coords (singletonChartBundle entry) bundle

/-- Prepending works on the short already materialized gate and output words. -/
theorem prependChartBundle_mem_FP {C E W : List Bool → List Bool}
    (hc : C ∈ FP) (he : E ∈ FP) (hw : W ∈ FP) :
    (fun x => prependChartBundle (Nat.fromBitsLE (C x)) (E x) (W x)) ∈ FP :=
  mergeChartWireTables_mem_FP hc (singletonChartBundle_mem_FP he) hw

/-- Serialize an indexed expression bundle in its built-in finite order. -/
def chartBundleWord {ι : Type*} {count : ℕ} (p : WireBundle ι count) (index : ι → ℕ)
    (code : RationalProgramLiterals p.program) : List Bool :=
  chartWireTable (⟨p.program, p.output⟩ : LabelledWires ι (Fin count)) (Equiv.refl _) index code

/-- The raw prepend has precisely the compiled bundle's gate and output numbering. -/
theorem prependChartBundle_spec {ι : Type*} {k : ℕ} (index : ι → ℕ) (coords : ℕ)
    (hindex : ∀ i, index i < coords) (es : Fin (k + 1) → RationalWireExpr ι) :
    let head := es 0
    let tail := fun i : Fin k => es i.succ
    prependChartBundle coords (head.compile.chartCode index head.compileLiterals)
      (chartBundleWord (WireBundle.compile tail) index (WireBundle.compileLiterals tail)) =
      chartBundleWord (WireBundle.compile es) index (WireBundle.compileLiterals es) := by
  dsimp only
  let h := (es 0).compile
  let rest := fun i : Fin k => es i.succ
  let t := WireBundle.compile rest
  let first := (es 0).compileLiterals
  let second := WireBundle.compileLiterals rest
  let q := t.program.renameVariables (Sum.inl : ι → ι ⊕ Fin h.program.size)
  have hrename : chartProgramWord index second =
      chartProgramWord (chartSegmentCoordinate coords index)
        (second.renameVariables (Sum.inl : ι → ι ⊕ Fin h.program.size)) :=
    (chartProgramWord_rename second index (chartSegmentCoordinate coords index) Sum.inl
      (fun _ => rfl)).symm
  unfold prependChartBundle mergeChartWireTables singletonChartBundle
    CompiledWire.chartCode chartBundleWord chartWireTable
  simp only [pairFst_pair, pairSnd_pair, chartProgramWord_count]
  change pair (appendChartTable coords (chartProgramWord index first) (chartProgramWord
    index second))
    (joinBitstringTables (bitstringListCode [indexedChartWire index h.output])
      (mapBitstringTable (fun _ => shiftChartGateWire h.program.size)
        (bitstringListCode (List.ofFn fun i => indexedChartWire index (t.output i))))) = _
  rw [hrename, appendChartTable_spec index coords hindex first _]
  apply congrArg (pair (chartProgramWord index (first.append (second.renameVariables Sum.inl))))
  rw [mapBitstringTable_spec, joinBitstringTables_spec]
  apply congrArg bitstringListCode
  let out (i : Fin (k + 1)) := indexedChartWire index ((WireBundle.compile es).output i)
  change [indexedChartWire index h.output] ++
    (List.ofFn fun i => indexedChartWire index (t.output i)).mapIdx (fun _ => shiftChartGateWire
      h.program.size) =
    List.ofFn out
  rw [List.ofFn_succ, List.singleton_append]
  congr 1
  · change indexedChartWire index h.output =
      indexedChartWire index (Sum.map id (h.program.firstGate q) h.output)
    cases h.output <;> rfl
  · apply List.ext_getElem
    · simp
    · intro j hj _
      rw [List.getElem_mapIdx, List.getElem_ofFn, List.getElem_ofFn]
      have hj' : j < k := by simpa using hj
      let i : Fin k := ⟨j, hj'⟩
      change shiftChartGateWire h.program.size (indexedChartWire index (t.output i)) =
        indexedChartWire index (Sum.map id (h.program.lastGate q) (t.output i))
      rw [shiftChartGateWire_spec]
      rfl

/-- The ordered fold compiles exactly the suffix-then-prepend recursion of the expression bundle. -/
theorem chartBundleFold_spec {ι : Type*} (index : ι → ℕ) (coords : ℕ)
    (hindex : ∀ i, index i < coords) {count : ℕ} (es : Fin count → RationalWireExpr ι) :
    (List.ofFn fun i => (es i).compile.chartCode index (es i).compileLiterals).foldr
      (prependChartBundle coords) emptyChartBundle =
      chartBundleWord (WireBundle.compile es) index (WireBundle.compileLiterals es) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih]
    exact prependChartBundle_spec index coords hindex es

end Sandwich
