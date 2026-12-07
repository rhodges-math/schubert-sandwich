import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleWriter

/-! # Numeric output pointers used by the chart slab compiler -/

namespace Sandwich

open Complexity Encodings

/-- The derivative circuit arrives with its complete ordered arithmetic gate table. -/
def chartDifferentialGates (word : List Bool) : List Bool := pairFst (pairFst word)

/-- Each pointer in the typed output table takes a bounded address lookup. -/
def chartDifferentialOutputPointer (word : List Bool) (output : ℕ) : List Bool :=
  bitstringListAt (pairSnd word) output

/-- The row pointer is read at the target gate and then at the free coordinate. -/
def chartDifferentialRowPointer (word : List Bool) (output direction : ℕ) : List Bool :=
  let ptr := chartDifferentialOutputPointer word output
  let rows := pairSnd (pairFst word)
  let idx := min (Nat.fromBitsLE (ptr.drop 1)) (pairFst rows).length
  bitstringListAt (bitstringListAt rows idx) direction

/-- The target pointer is written without reading any arithmetic value. -/
theorem chartDifferentialOutputPointer_mem_FP {W : List Bool → List Bool} {O : List Bool → ℕ}
    (hw : W ∈ FP) (ho : UnaryFn O) :
    (fun x => chartDifferentialOutputPointer (W x) (O x)) ∈ FP :=
  bitstringListAt_mem_FP (mem_FP_comp hw pairSnd_mem_FP) ho

/-- The outer row index is saturated at the number of stored rows on arbitrary words. -/
theorem chartDifferentialRowPointer_mem_FP {W : List Bool → List Bool} {O D : List Bool → ℕ}
    (hw : W ∈ FP) (ho : UnaryFn O) (hd : UnaryFn D) :
    (fun x => chartDifferentialRowPointer (W x) (O x) (D x)) ∈ FP := by
  have out := chartDifferentialOutputPointer_mem_FP hw ho
  have val := drop_mem_FP out (UnaryFn.const 1)
  have rows := mem_FP_comp (mem_FP_comp hw pairFst_mem_FP) pairSnd_mem_FP
  have cap := UnaryFn.length (mem_FP_comp rows pairFst_mem_FP)
  have idx := UnaryFn.fromBitsLE_min val cap
  exact bitstringListAt_mem_FP (bitstringListAt_mem_FP rows idx) hd

/-- Cap any decoded pointer at the number of gates before using its numerical value. -/
def chartGateNumber (gates : List Bool) (pointer : List Bool) : ℕ :=
  min (Nat.fromBitsLE (pointer.drop 1)) (pairFst gates).length

/-- The numerical value is unary only within the size of its materialized arithmetic table. -/
theorem chartGateNumber_unary {G P : List Bool → List Bool} (hg : G ∈ FP) (hp : P ∈ FP) :
    UnaryFn (fun x => chartGateNumber (G x) (P x)) :=
  UnaryFn.fromBitsLE_min (drop_mem_FP hp (UnaryFn.const 1))
    (UnaryFn.length (mem_FP_comp hg pairFst_mem_FP))

/-- A valid emitted gate pointer decodes to its original number. -/
theorem chartGateNumber_spec {ι : Type*} {p : TargetRationalProgram ι} (index : ι → ℕ)
    (lits : RationalProgramLiterals p) (i : Fin p.size) :
    chartGateNumber (chartProgramWord index lits) (indexedChartWire index (Sum.inr i)) = i.val := by
  unfold chartGateNumber
  rw [chartProgramWord_count]
  simp [indexedChartWire, Nat.fromBitsLE_bits]

end Sandwich
