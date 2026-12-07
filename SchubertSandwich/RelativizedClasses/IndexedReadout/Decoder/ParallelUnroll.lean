import SchubertSandwich.RelativizedClasses.IndexedParallel
import SchubertSandwich.RelativizedClasses.ZimandHardness

/-! # Consecutive layers as topologically ordered ordinary gates -/

namespace RelativizedClasses

open Complexity

/-- A topological address consists of its layer followed by its position within that layer. -/
def parallelLayerAddress (width layer : ℕ) (wire : Fin width) : ℕ :=
  layer * width + wire.val

private theorem parallelLayerAddress_lt (width layer : ℕ) (wire : Fin width) :
    parallelLayerAddress width layer wire < (layer + 1) * width := by
  unfold parallelLayerAddress
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_lt_add_left wire.isLt _

private theorem parallelLayerAddress_div {width : ℕ} (layer : ℕ) (wire : Fin width) :
    parallelLayerAddress width layer wire / width = layer := by
  unfold parallelLayerAddress
  have hw : 0 < width := wire.isLt.pos
  rw [Nat.mul_comm layer width, Nat.mul_add_div hw, Nat.div_eq_of_lt wire.isLt, Nat.add_zero]

private theorem parallelLayerAddress_mod {width : ℕ} (layer : ℕ) (wire : Fin width) :
    parallelLayerAddress width layer wire % width = wire.val := by
  unfold parallelLayerAddress
  rw [Nat.mul_comm layer width, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt wire.isLt]

/-- A parallel instruction reads only the preceding layer's known ordinary gate addresses. -/
def ParallelBitGate.toOracleGate {width inputCount earlier : ℕ}
    (previous : Fin width → Fin earlier) : ParallelBitGate width → OracleGate inputCount earlier
  | .constant b => .constant b
  | .copy j => .conj (previous j) (previous j)
  | .neg j => .neg (previous j)
  | .conj j k => .conj (previous j) (previous k)
  | .disj j k => .disj (previous j) (previous k)

private def precedingLayerAddress (c : ParallelBitCircuit) (i : ℕ) (j : Fin c.width)
    (hi : 0 < i / c.width) : Fin i := by
  have h := parallelLayerAddress_lt c.width (i / c.width - 1) j
  have hsum : i / c.width - 1 + 1 = i / c.width := by omega
  rw [hsum, Nat.mul_comm] at h
  have he := Nat.mod_add_div i c.width
  have hle : c.width * (i / c.width) ≤ i := by omega
  exact ⟨_, h.trans_le hle⟩

/-- Gate number layer times width plus wire belongs to just that copy of the layer. -/
def ParallelBitCircuit.unrolledGate (c : ParallelBitCircuit) (hw : 0 < c.width)
    (i : Fin ((c.depth + 1) * c.width)) : OracleGate c.literalCount i.val := by
  let layer := i.val / c.width
  by_cases hl : layer = 0
  · exact if h : i.val < c.literalCount then .input ⟨i.val, h⟩ else .constant false
  have hi : 0 < i.val / c.width := Nat.pos_of_ne_zero hl
  have hbound : i.val / c.width < c.depth + 1 :=
    (Nat.div_lt_iff_lt_mul hw).mpr i.isLt
  let gate := c.gate ⟨layer - 1, by dsimp [layer]; omega⟩
    ⟨i.val % c.width, Nat.mod_lt _ hw⟩
  exact gate.toOracleGate (fun j => precedingLayerAddress c i.val j hi)

private theorem ParallelBitCircuit.layerGate_lt (c : ParallelBitCircuit) {layer : ℕ}
    (wire : Fin c.width) (h : layer ≤ c.depth) :
    parallelLayerAddress c.width layer wire < (c.depth + 1) * c.width :=
  (parallelLayerAddress_lt _ _ wire).trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))

/-- The unrolling has one ordinary gate per bit of each layer. -/
abbrev ParallelBitCircuit.unroll (c : ParallelBitCircuit) (hw : 0 < c.width) :
    OracleCircuit c.literalCount where
  gateCount := (c.depth + 1) * c.width
  gate := c.unrolledGate hw
  output := ⟨0, Nat.mul_pos (by omega) hw⟩

/-- Read the gate for a layer and wire in the unrolled descriptions. -/
def ParallelBitCircuit.unrollPort (c : ParallelBitCircuit) {layer : ℕ}
    (wire : Fin c.width) (h : layer ≤ c.depth) : Fin ((c.depth + 1) * c.width) :=
  ⟨parallelLayerAddress c.width layer wire, c.layerGate_lt wire h⟩


private theorem ParallelBitCircuit.unrolledGate_output (c : ParallelBitCircuit) (hw : 0 < c.width)
    (i : Fin ((c.depth + 1) * c.width)) {layer : ℕ} {wire : Fin c.width} (h : layer < c.depth)
    (hd : i.val / c.width = layer + 1) (hm : i.val % c.width = wire.val) :
    c.unrolledGate hw i = (c.gate ⟨layer, h⟩ wire).toOracleGate
      (fun j => precedingLayerAddress c i.val j (by omega)) := by
  unfold unrolledGate
  dsimp only
  rw [dite_eq_right (by omega : i.val / c.width ≠ 0)]
  have h₁ : i.val / c.width - 1 = layer := by omega
  have h₂ : (⟨i.val / c.width - 1, by omega⟩ : Fin c.depth) = ⟨layer, h⟩ :=
    Fin.ext h₁
  have h₃ : (⟨i.val % c.width, Nat.mod_lt _ hw⟩ : Fin c.width) = wire := Fin.ext hm
  rw [h₂, h₃]

private theorem parallelGate_eval {n width : ℕ} (circuit : OracleCircuit n)
    (oracle : Language) (input : Fin n → Bool) (i : Fin circuit.gateCount)
    (instruction : ParallelBitGate width) (previous : Fin width → Fin i.val)
    (h : circuit.gate i = instruction.toOracleGate previous) :
    circuit.evalGate oracle input i =
      instruction.eval (fun j => circuit.evalGate oracle input (Fin.castLE i.isLt.le
        (previous j))) := by
  cases instruction <;> rw [OracleCircuit.evalGate.eq_def, h] <;>
    simp [ParallelBitGate.toOracleGate, ParallelBitGate.eval, Fin.castLE]

/-- At each layer the ordinary circuit computes exactly the simultaneous semantics. -/
theorem ParallelBitCircuit.evalGate_unroll (c : ParallelBitCircuit) (hw : 0 < c.width)
    (Q : Language) (input : Fin c.literalCount → Bool) (layer : ℕ) (hl : layer ≤ c.depth)
    (wire : Fin c.width) :
    (c.unroll hw).evalGate Q input (c.unrollPort wire hl) = c.layer input layer wire := by
  induction layer generalizing wire with
  | zero =>
    let i := c.unrollPort wire hl
    have hdiv : i.val / c.width = 0 := parallelLayerAddress_div 0 wire
    have hgate : (c.unroll hw).gate i =
        if h : wire.val < c.literalCount then .input ⟨wire.val, h⟩ else .constant false := by
      change c.unrolledGate hw i = _
      unfold unrolledGate
      dsimp only
      rw [dite_eq_left hdiv]
      dsimp only [i, unrollPort, parallelLayerAddress]
      simp only [Nat.zero_mul, Nat.zero_add]
    change (c.unroll hw).evalGate Q input i = _
    rw [OracleCircuit.evalGate.eq_def, hgate]
    dsimp only [ParallelBitCircuit.layer]
    by_cases hi : wire.val < c.literalCount
    · rw [dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right hi, dite_eq_right hi]
  | succ layer ih =>
    let i := c.unrollPort wire hl
    have hs : layer < c.depth := hl
    have hd : i.val / c.width = layer + 1 := parallelLayerAddress_div (layer + 1) wire
    have hm : i.val % c.width = wire.val := parallelLayerAddress_mod _ wire
    let previous (j : Fin c.width) := precedingLayerAddress c i.val j (by omega)
    have hgate : (c.unroll hw).gate i = (c.gate ⟨layer, hs⟩ wire).toOracleGate previous :=
      c.unrolledGate_output hw i hs hd hm
    change (c.unroll hw).evalGate Q input i = _
    rw [parallelGate_eval _ _ _ _ _ _ hgate]
    change _ = (if h : layer < c.depth then
      (c.gate ⟨layer, h⟩ wire).eval (c.layer input layer) else false)
    rw [dite_eq_left hs]
    congr 1
    funext j
    have he : Fin.castLE i.isLt.le (previous j) = c.unrollPort j hs.le := by
      apply Fin.ext
      change parallelLayerAddress c.width (i.val / c.width - 1) j = _
      rw [hd, Nat.add_sub_cancel]
      rfl
    rw [he, ih hs.le j]

end RelativizedClasses

