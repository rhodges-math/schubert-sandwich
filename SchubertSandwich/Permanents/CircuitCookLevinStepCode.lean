import SchubertSandwich.Permanents.CircuitCookLevinAtomIndex
import SchubertSandwich.Permanents.CircuitCookLevinFormulaIndex
import SchubertSandwich.Permanents.CircuitCookLevinRunIndex

/-! # Effective gate addresses in a machine step

Every step gate is a disjunction of two signed wires. All its positions
come from the rectangular layout and the fixed transition table.
-/

namespace Permanents

open Complexity Complexity.SAT

/-- Absolute variable number of the first gate in one signal block. -/
def circuitStepBlockBase (machine : NTM 1) (positions inputs step signal : ℕ) : ℕ :=
  circuitRunWidth machine positions inputs step +
    signal * circuitStepStride machine positions

/-- The left literal at a specified step-gate address. -/
def circuitStepGateLeft (machine : NTM 1) (positions inputs step signal offset : ℕ) : Lit :=
  circuitFormulaLeft (circuitStepBlockBase machine positions inputs step signal) 8
    (circuitReadCount machine positions) (circuitTrueWire inputs) (circuitFalseWire inputs) offset

/-- The right literal at a specified step-gate address. -/
noncomputable def circuitStepGateRight (machine : NTM 1)
    (positions inputs step signal offset : ℕ) : Lit :=
  circuitFormulaRight (circuitStepBlockBase machine positions inputs step signal) 8
    (circuitReadCount machine positions) (circuitReadAtomWire machine positions inputs step signal)
    offset

/-- A step address selects the gate whose two literal fields are computed arithmetically. -/
theorem circuitRunGates_getStepCode (machine : NTM 1) (positions : ℕ) (hpos : 0 < positions)
    (fixedInput : Assignment) (inputs steps t : ℕ) (ht : t < steps)
    (signal : Fin (circuitSignalCount machine positions))
    (offset : ℕ) (hoffset : offset < circuitStepStride machine positions) :
    let earlier := circuitRunGates machine positions fixedInput inputs t
    let gates := circuitRunGates machine positions fixedInput inputs steps
    gates[earlier.length + (signal.val * circuitStepStride machine positions + offset)]? =
      some (.or (circuitStepGateLeft machine positions inputs t signal.val offset)
        (circuitStepGateRight machine positions inputs t signal.val offset)) := by
  dsimp only
  rw [circuitRunGates_getStep machine positions fixedInput inputs steps t ht signal offset hoffset]
  let one := circuitTrueWire inputs
  let zero := circuitFalseWire inputs
  let prev := fun s => circuitRunWire machine positions inputs s t
  let terms := circuitStepTerms machine positions false one zero prev signal
  have hlen : terms.length = circuitReadCount machine positions :=
    circuitStepTerms_length _ _ _ _ _ _ _
  have hcount : 0 < terms.length := by
    rw [hlen, circuitReadCount]
    exact Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨machine.qstart⟩)
      (Nat.mul_pos (Nat.mul_pos hpos (Nat.mul_pos hpos hpos)) (by decide))
  have hatom (row : Fin terms.length) (col : Fin 8) :
      terms[row.val][col.val]? =
        some (circuitReadAtomWire machine positions inputs t signal.val row.val col.val) := by
    let packed : Fin (circuitReadCount machine positions) :=
      ⟨row.val, by rw [← hlen]; exact row.isLt⟩
    exact (circuitStepTerms_get machine positions false one zero prev signal packed col).trans
      (congrArg some (circuitReadAtomWire_eq machine positions inputs t signal packed col).symm)
  have hsize : offset < terms.length * 8 + terms.length + 1 := by
    rw [hlen]
    exact hoffset
  have hg := circuitFormula_get (circuitStepBlockBase machine positions inputs t signal.val)
    8 one zero terms (by decide) hcount
    (fun _ h => circuitStepTerms_row_length machine positions false one zero prev signal h)
    _ hatom offset hsize
  rw [hlen] at hg
  exact hg

/-- Computing the base of a signal block is polynomial time. -/
theorem circuitStepBlockBase_unary (machine : NTM 1)
    {positions inputs step signal : List Bool → ℕ}
    (hp : UnaryFn positions) (hi : UnaryFn inputs) (ht : UnaryFn step) (hs : UnaryFn signal) :
    UnaryFn fun z => circuitStepBlockBase machine (positions z) (inputs z) (step z) (signal z) :=
  (circuitRunWidth_unary machine hp hi ht).add (hs.mul (circuitStepStride_unary machine hp))

/-- The left literal of a step gate is polynomial-time writable. -/
theorem circuitStepGateLeft_mem_FP (machine : NTM 1)
    {positions inputs step signal offset : List Bool → ℕ}
    (hp : UnaryFn positions) (hi : UnaryFn inputs) (ht : UnaryFn step)
    (hs : UnaryFn signal) (ho : UnaryFn offset) :
    LiteralFn fun z => circuitStepGateLeft machine
      (positions z) (inputs z) (step z) (signal z) (offset z) := by
  let c := UnaryFn.const
  have hbase := circuitStepBlockBase_unary machine hp hi ht hs
  have hrows := circuitReadCount_unary machine hp
  have hand := hrows.mul (c 8)
  have hor := hand.add hrows
  have hprev := LiteralFn.mkIndex true ((hbase.add ho).sub (c 1))
  have hlast := LiteralFn.mkIndex true (((hbase.add hand).add hrows).sub (c 1))
  exact LiteralFn.ite (FPPred.lt ho hand)
    (LiteralFn.ite (FPPred.eq (ho.mod (c 8)) (c 0)) (LiteralFn.mkIndex true hi).neg hprev)
    (LiteralFn.ite (FPPred.lt ho hor)
      (LiteralFn.ite (FPPred.eq ho hand) (LiteralFn.mkIndex true (hi.add (c 1))) hprev) hlast)

/-- The right literal of a step gate is polynomial-time writable. -/
theorem circuitStepGateRight_mem_FP (machine : NTM 1)
    {positions inputs step signal offset : List Bool → ℕ}
    (hp : UnaryFn positions) (hi : UnaryFn inputs) (ht : UnaryFn step)
    (hs : UnaryFn signal) (ho : UnaryFn offset) :
    LiteralFn fun z => circuitStepGateRight machine
      (positions z) (inputs z) (step z) (signal z) (offset z) := by
  let c := UnaryFn.const
  have hbase := circuitStepBlockBase_unary machine hp hi ht hs
  have hrows := circuitReadCount_unary machine hp
  have hand := hrows.mul (c 8)
  have hor := hand.add hrows
  have hatom := circuitReadAtomWire_mem_FP machine hp hi ht hs (ho.div (c 8)) (ho.mod (c 8))
  have hread := LiteralFn.mkIndex false
    ((hbase.add (((ho.sub hand).add (c 1)).mul (c 8))).sub (c 1))
  have hlast := LiteralFn.mkIndex true (((hbase.add hand).add hrows).sub (c 1))
  exact LiteralFn.ite (FPPred.lt ho hand) hatom.neg
    (LiteralFn.ite (FPPred.lt ho hor) hread hlast)

end Permanents
