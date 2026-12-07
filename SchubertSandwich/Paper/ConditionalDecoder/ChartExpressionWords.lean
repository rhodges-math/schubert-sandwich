import SchubertSandwich.Paper.ConditionalDecoder.ChartGateAppend

/-! # Compact compilation of a numbered expression tree -/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses LinearProgramming RealAlgebraicSets

/-- A chart expression word has an ordered arithmetic table and one designated wire. -/
def CompiledWire.chartCode {ι : Type*} (p : CompiledWire ι) (index : ι → ℕ)
    (literals : RationalProgramLiterals p.program) : List Bool :=
  pair (chartProgramWord index literals) (indexedChartWire index p.output)

/-- The code for an original variable requires no gate and retains its coordinate. -/
def chartVariableWord (i : ℕ) : List Bool := pair (bitstringListCode []) (false :: i.bits)

/-- A scalar is a single descriptor with the literal's exact numerator and denominator. -/
def chartLiteralWord (q : List Bool) : List Bool :=
  pair (bitstringListCode [[false, false, false] ++ q]) [true]

/-- The fixed integer field of the four binary opcodes. -/
def chartBinaryTag : WireBinOp → List Bool
  | .add => [true, false, false]
  | .sub => [false, true, false]
  | .mul => [true, true, false]
  | .div => [false, false, true]

/-- The tag and wire fields are the entire descriptor of a binary arithmetic gate. -/
theorem chartBinaryTag_spec {ι : Type*} {k : ℕ} (op : WireBinOp) (index : ι → ℕ)
    (a b : ι ⊕ Fin k) (literal : ℚ) :
    chartArithmeticGateWord index literal (op.gate a b) =
      chartBinaryTag op ++ pair (indexedChartWire index a) (indexedChartWire index b) := by
  cases op <;> rfl

/-- Literal and variable compilers produce the exact typed descriptors. -/
theorem chartVariableWord_spec {ι : Type*} (index : ι → ℕ) (i : ι) :
    chartVariableWord (index i) = (CompiledWire.input i).chartCode index (CompiledWire.inputLiterals
      i) := rfl

/-- A literal's output is the first saved gate. -/
theorem chartLiteralWord_spec {ι : Type*} (index : ι → ℕ) (q : ℚ) :
    chartLiteralWord (chartRationalWord q) =
      (CompiledWire.literal q).chartCode index (CompiledWire.literalLiterals q) := rfl

/-- The variable word is polynomial time in the binary input index. -/
theorem chartVariableWord_mem_FP {I : List Bool → List Bool} (hi : I ∈ FP) :
    (fun x => chartVariableWord (Nat.fromBitsLE (I x))) ∈ FP := by
  have norm : (fun x => (Nat.fromBitsLE (I x)).bits) ∈ FP :=
    mem_FP_of_eq (binaryAddressAdd_mem_FP hi (constFn_mem_FP []))
      (fun x => congrArg Nat.bits (Nat.add_zero (Nat.fromBitsLE (I x))))
  exact mem_FP_pair (constFn_mem_FP (bitstringListCode []))
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) norm)

/-- Combine two independent expression words and publish the operation at the very end. -/
def chartBinaryWord (coordinates : ℕ) (op : WireBinOp) (left right : List Bool) : List Bool :=
  let before := pairFst left
  let after := pairFst right
  let a := (pairFst before).length
  let b := (pairFst after).length
  let gate := chartBinaryTag op ++ pair (pairSnd left) (shiftChartGateWire a (pairSnd right))
  pair (appendChartGate (appendChartTable coordinates before after) gate)
    (true :: (a + b).bits)

/-- Relocating both subexpressions and emitting their final operation is polynomial time. -/
theorem chartBinaryWord_mem_FP (op : WireBinOp) {C A B : List Bool → List Bool}
    (hc : C ∈ FP) (ha : A ∈ FP) (hb : B ∈ FP) :
    (fun x => chartBinaryWord (Nat.fromBitsLE (C x)) op (A x) (B x)) ∈ FP := by
  have before := mem_FP_comp ha pairFst_mem_FP
  have after := mem_FP_comp hb pairFst_mem_FP
  have first := UnaryFn.length (mem_FP_comp before pairFst_mem_FP)
  have second := UnaryFn.length (mem_FP_comp after pairFst_mem_FP)
  have rhs := shiftChartGateWire_mem_FP (bits_mem_FP first) (mem_FP_comp hb pairSnd_mem_FP)
  have rhs' : (fun x => shiftChartGateWire (pairFst (pairFst (A x))).length (pairSnd
    (B x))) ∈ FP := by
    simpa only [Function.comp_apply, Nat.fromBitsLE_bits] using rhs
  have gate := Cobham.appendFn_mem_FP (constFn_mem_FP (chartBinaryTag op))
    (mem_FP_pair (mem_FP_comp ha pairSnd_mem_FP) rhs')
  have out := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (bits_mem_FP (first.add second))
  exact mem_FP_pair (appendChartGate_mem_FP (appendChartTable_mem_FP hc before after) gate) out

/-- The three packed expression constructors retain the real program's exact literal data. -/
theorem chartBinaryWord_spec {ι : Type*} (index : ι → ℕ) (coords : ℕ)
    (hindex : ∀ i, index i < coords) (op : WireBinOp) (a b : CompiledWire ι)
    (la : RationalProgramLiterals a.program) (lb : RationalProgramLiterals b.program) :
    chartBinaryWord coords op (a.chartCode index la) (b.chartCode index lb) =
      (CompiledWire.binary op a b).chartCode index (CompiledWire.binaryLiterals op la lb) := by
  let p := a.program
  let q := b.program.renameVariables (Sum.inl : ι → ι ⊕ Fin p.size)
  let first := Sum.map id (p.firstGate q) a.output
  let second := Sum.map id (p.lastGate q) b.output
  let gate := op.gate first second
  have hSound : ∀ r, gate = .constant r → r = ((0 : ℚ) : ℝ) := by
    intro r hr
    cases op <;> simp [gate, WireBinOp.gate] at hr
  have hfirst : indexedChartWire index a.output = indexedChartWire index first := by
    unfold first
    cases a.output <;> rfl
  have hsecond : shiftChartGateWire p.size (indexedChartWire index b.output) =
      indexedChartWire index second := by
    rw [shiftChartGateWire_spec]
    rfl
  have hrename : chartProgramWord index lb =
      chartProgramWord (chartSegmentCoordinate coords index)
        (lb.renameVariables (Sum.inl : ι → ι ⊕ Fin p.size)) := by
    symm
    exact chartProgramWord_rename lb index (chartSegmentCoordinate coords index) Sum.inl
      (fun _ => rfl)
  unfold chartBinaryWord CompiledWire.chartCode
  simp only [pairFst_pair, pairSnd_pair, chartProgramWord_count]
  rw [hfirst, hsecond, ← chartBinaryTag_spec op index first second 0]
  rw [hrename, appendChartTable_spec index coords hindex la _]
  rw [appendChartGate_spec index _ gate 0 hSound]
  rfl

end Sandwich
