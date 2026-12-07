import SchubertSandwich.Permanents.CircuitCookLevinSignalFields
import SchubertSandwich.Permanents.CircuitCookLevinUniform

/-! # Effective configuration indices

Each of the four numerical fields has a unary polynomial-time encoder.
Decoded signal and read indices use the ordinary arithmetic operations.
-/

namespace Permanents

open Complexity Complexity.SAT

/-- Each of the numerical signal fields is polynomial-time in unary. -/
structure CircuitSignalFieldsFn (fields : List Bool → CircuitSignalFields) : Prop where
  /-- The kind of signal. -/
  kind : UnaryFn fun x => (fields x).kind
  /-- The tape index. -/
  tape : UnaryFn fun x => (fields x).tape
  /-- The position or control-state index. -/
  position : UnaryFn fun x => (fields x).position
  /-- The symbol index. -/
  symbol : UnaryFn fun x => (fields x).symbol

/-- Branching on a polynomial-time test preserves effective signal fields. -/
theorem CircuitSignalFieldsFn.ite {test : List Bool → Prop} [DecidablePred test]
    (ht : FPPred test) {a b : List Bool → CircuitSignalFields}
    (ha : CircuitSignalFieldsFn a) (hb : CircuitSignalFieldsFn b) :
    CircuitSignalFieldsFn (fun x => if test x then a x else b x) := by
  have field (get : CircuitSignalFields → ℕ)
      (h1 : UnaryFn (get ∘ a)) (h2 : UnaryFn (get ∘ b)) :
      UnaryFn fun x => get (if test x then a x else b x) :=
    (UnaryFn.ite ht h1 h2).of_eq fun x => by by_cases hp : test x <;> simp [hp]
  exact ⟨field _ ha.kind hb.kind, field _ ha.tape hb.tape,
    field _ ha.position hb.position, field _ ha.symbol hb.symbol⟩

/-- The arithmetic decoder writes all four signal fields in polynomial time. -/
theorem circuitSignalFieldsAt_unary {states width index : List Bool → ℕ}
    (hstates : UnaryFn states) (hwidth : UnaryFn width) (hi : UnaryFn index) :
    CircuitSignalFieldsFn fun x => circuitSignalFieldsAt (states x) (width x) (index x) := by
  let c := UnaryFn.const
  have hheads := hstates.add ((c 3).mul hwidth)
  have hbefore := hi.sub hstates
  have hafter := hbefore.sub ((c 3).mul hwidth)
  have hcells := hwidth.mul (c 4)
  have hwithin := hafter.mod hcells
  exact CircuitSignalFieldsFn.ite (FPPred.lt hi hstates)
    ⟨c 0, c 0, hi, c 0⟩
    (CircuitSignalFieldsFn.ite (FPPred.lt hi hheads)
      ⟨c 1, hbefore.div hwidth, hbefore.mod hwidth, c 0⟩
      ⟨c 2, hafter.div hcells, hwithin.div (c 4), hwithin.mod (c 4)⟩)

/-- The arithmetic encoder writes the signal index in polynomial time. -/
theorem CircuitSignalFieldsFn.index_unary {states width : List Bool → ℕ}
    (hstates : UnaryFn states) (hwidth : UnaryFn width)
    {fields : List Bool → CircuitSignalFields} (h : CircuitSignalFieldsFn fields) :
    UnaryFn fun x => (fields x).index (states x) (width x) := by
  let c := UnaryFn.const
  have htape := hwidth.mul h.tape
  exact UnaryFn.ite (FPPred.eq h.kind (c 0)) h.position
    (UnaryFn.ite (FPPred.eq h.kind (c 1))
      (hstates.add (h.position.add htape))
      (hstates.add (((c 3).mul hwidth).add
        ((h.symbol.add ((c 4).mul h.position)).add ((hwidth.mul (c 4)).mul h.tape)))))

/-- A specified coordinate of a packed triple can be read in unary. -/
theorem circuitTripleDigit_unary {radix code : List Bool → ℕ}
    (hr : UnaryFn radix) (hc : UnaryFn code) (tape : Fin 3) :
    UnaryFn fun z => circuitTripleDigit (radix z) (code z) tape := by
  let pairRadix := hr.mul hr
  fin_cases tape
  · exact hc.div pairRadix
  · exact (hc.mod pairRadix).div hr
  · exact (hc.mod pairRadix).mod hr

/-- The control-state index of a read tuple can be produced in unary. -/
theorem circuitReadStateCode_unary {width index : List Bool → ℕ}
    (hw : UnaryFn width) (hi : UnaryFn index) :
    UnaryFn fun z => circuitReadStateCode (width z) (index z) :=
  hi.div ((hw.mul (hw.mul hw)).mul (UnaryFn.const (4 * (4 * 4))))

/-- A read head position can be produced in unary. -/
theorem circuitReadPositionCode_unary {width index : List Bool → ℕ}
    (hw : UnaryFn width) (hi : UnaryFn index) (tape : Fin 3) :
    UnaryFn fun z => circuitReadPositionCode (width z) (index z) tape :=
  let symbols := UnaryFn.const (4 * (4 * 4))
  let slots := (hw.mul (hw.mul hw)).mul symbols
  circuitTripleDigit_unary hw ((hi.mod slots).div symbols) tape

/-- A read symbol index can be produced in unary. -/
theorem circuitReadSymbolCode_unary {width index : List Bool → ℕ}
    (hw : UnaryFn width) (hi : UnaryFn index) (tape : Fin 3) :
    UnaryFn fun z => circuitReadSymbolCode (width z) (index z) tape :=
  let symbols := UnaryFn.const (4 * (4 * 4))
  let slots := (hw.mul (hw.mul hw)).mul symbols
  circuitTripleDigit_unary (UnaryFn.const 4) ((hi.mod slots).mod symbols) tape

/-- Compute the wire of a preceding signal from its numerical layer and slot. -/
def circuitRunWireAt (machine : NTM 1) (positions inputs step index : ℕ) : Lit :=
  if step = 0 then ⟨true, inputs + (index + 2)⟩ else
    ⟨true, circuitRunWidth machine positions inputs (step - 1) +
      (index + 1) * circuitStepStride machine positions - 1⟩

/-- The arithmetic address agrees with the signal wire. -/
theorem circuitRunWireAt_eq (machine : NTM 1) (positions inputs step : ℕ)
    (signal : CircuitSignal machine.Q) (hs : signal.inWindow positions) :
    circuitRunWireAt machine positions inputs step
        ((signal.fields machine).index (Fintype.card machine.Q) positions) =
      circuitRunWire machine positions inputs signal step := by
  rw [signal.fields_index machine positions hs]
  cases step <;> rfl

/-- Both fields of an addressed run wire are polynomial-time writable. -/
theorem circuitRunWireAt_mem_FP (machine : NTM 1) {positions inputs step index : List Bool → ℕ}
    (hp : UnaryFn positions) (hw : UnaryFn inputs) (ht : UnaryFn step) (hi : UnaryFn index) :
    LiteralFn fun x => circuitRunWireAt machine (positions x) (inputs x) (step x) (index x) := by
  have hzero := FPPred.eq ht (UnaryFn.const 0)
  have hbase := circuitRunWidth_unary machine hp hw (ht.sub (UnaryFn.const 1))
  have hstride := circuitStepStride_unary machine hp
  exact LiteralFn.ite hzero
    (LiteralFn.mkIndex true (hw.add (hi.add (UnaryFn.const 2))))
    (LiteralFn.mkIndex true
      ((hbase.add ((hi.add (UnaryFn.const 1)).mul hstride)).sub (UnaryFn.const 1)))

end Permanents
