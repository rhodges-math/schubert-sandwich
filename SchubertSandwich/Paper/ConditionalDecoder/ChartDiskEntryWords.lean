import SchubertSandwich.Paper.ConditionalDecoder.ChartPrimitiveWords
import SchubertSandwich.Paper.ConditionalChartFactorWires

/-! # Select one scalar entry of a compact chart rotation -/

noncomputable section

namespace Sandwich

open Complexity LinearProgramming RelativizedClasses

private def chartZeroWord : List Bool := chartLiteralWord (chartRationalWord 0)
private def chartOneWord : List Bool := chartLiteralWord (chartRationalWord 1)

private abbrev onAdjacentBlock (i label : ℕ) : Prop := i = label ∨ i = label + 1

/-- Once the two radial and two phase fields are written, an entry uses a fixed number of gates. -/
def chartDiskEntryWords (coords label row col : ℕ) (radial phase : List Bool × List Bool) :
    List Bool × List Bool :=
  let inBlock := onAdjacentBlock row label ∧ onAdjacentBlock col label
  let product := chartBinaryWord coords .mul radial.2 phase.1
  let imaginary := chartBinaryWord coords .mul radial.2 phase.2
  (if inBlock then
      if row = col then radial.1
      else if row = label then chartBinaryWord coords .sub chartZeroWord product else product
    else if row = col then chartOneWord else chartZeroWord,
    if inBlock then if row = col then chartZeroWord else imaginary else chartZeroWord)

private theorem binaryEqual_fpPred {A B : List Bool → List Bool} (ha : A ∈ FP) (hb : B ∈ FP) :
    FPPred (fun x => Nat.fromBitsLE (A x) = Nat.fromBitsLE (B x)) :=
  ((binaryAddressLt_fpPred ha hb).not.and (binaryAddressLt_fpPred hb ha).not).of_iff
    (fun _ => by omega)

private theorem onAdjacentBlock_fpPred {I L : List Bool → List Bool} (hi : I ∈ FP) (hl : L ∈ FP) :
    FPPred (fun x => onAdjacentBlock (Nat.fromBitsLE (I x)) (Nat.fromBitsLE (L x))) := by
  have hn := binaryAddressAdd_mem_FP hl (constFn_mem_FP [true])
  exact ((binaryEqual_fpPred hi hl).or (binaryEqual_fpPred hi hn)).of_iff fun _ => by
    simp only [Nat.fromBitsLE_bits, onAdjacentBlock]
    rfl

/-- Fixed-size arithmetic templates and the block's unary positions give FP entry words. -/
theorem chartDiskEntryWords_mem_FP {C L I J A R P S : List Bool → List Bool}
    (hc : C ∈ FP) (hl : L ∈ FP) (hi : I ∈ FP) (hj : J ∈ FP)
    (ha : A ∈ FP) (hr : R ∈ FP) (hp : P ∈ FP) (hs : S ∈ FP) :
    let entry := fun x => chartDiskEntryWords (Nat.fromBitsLE (C x)) (Nat.fromBitsLE (L x))
      (Nat.fromBitsLE (I x)) (Nat.fromBitsLE (J x)) (A x, R x) (P x, S x)
    ((fun x => (entry x).1) ∈ FP) ∧ ((fun x => (entry x).2) ∈ FP) := by
  have hblock := (onAdjacentBlock_fpPred hi hl).and (onAdjacentBlock_fpPred hj hl)
  have hdiag := binaryEqual_fpPred hi hj
  have hrow := binaryEqual_fpPred hi hl
  have hx := chartBinaryWord_mem_FP .mul hc hr hp
  have hy := chartBinaryWord_mem_FP .mul hc hr hs
  have hz := constFn_mem_FP chartZeroWord
  have hplus := constFn_mem_FP chartOneWord
  have hneg := chartBinaryWord_mem_FP .sub hc hz hx
  exact ⟨FPPred.ite_mem_FP hblock
    (FPPred.ite_mem_FP hdiag ha (FPPred.ite_mem_FP hrow hneg hx))
    (FPPred.ite_mem_FP hdiag hplus hz),
    FPPred.ite_mem_FP hblock (FPPred.ite_mem_FP hdiag hz hy) hz⟩

private theorem adjacentIndex_equal_iff {n : ℕ} {label : ℕ} (i j : Fin n)
    (hi : onAdjacentBlock i.val label) (hj : onAdjacentBlock j.val label) :
    (if i.val = label then (0 : Fin 2) else 1) = (if j.val = label then 0 else 1) ↔ i.val
      = j.val := by
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj]

/-- Branching on the matrix indices produces the same two expressions as the chart disk factor. -/
theorem chartDiskEntryWords_spec {n : ℕ} (c : TargetChart n) (adjacent : Fin (n - 1))
    (r θ : Fin (2 * (n * n))) (hθ : ¬θ.val < n * (n - 1))
    (index : c.Free → ℕ) (coords : ℕ) (hcoord : ∀ i, index i < coords) (i j : Fin n) :
    let radial := (Sandwich.radialFactors) c r
    let phase := chartPhaseExpr c θ hθ
    let entry := chartDiskExpr c adjacent r θ hθ i j
    chartDiskEntryWords coords adjacent.val i.val j.val
      (radial.1.chartWord index, radial.2.chartWord index) (phase.1.chartWord index,
        phase.2.chartWord index) =
      (entry.1.chartWord index, entry.2.chartWord index) := by
  unfold chartDiskEntryWords chartDiskExpr
  dsimp only
  by_cases h : onAdjacentBlock i.val adjacent.val ∧ onAdjacentBlock j.val adjacent.val
  · simp only [ite_eq_left h]
    let blockEntry := (Sandwich.localBlock) c r θ hθ
      (if i.val = adjacent.val then 0 else 1) (if j.val = adjacent.val then 0 else 1)
    change _ = (blockEntry.1.chartWord index, blockEntry.2.chartWord index)
    dsimp only [blockEntry]
    rw [show ((Sandwich.localBlock) c r θ hθ :
      MatrixWireExpr c.Free 2) = (fun a b =>
      let radial := (Sandwich.radialFactors) c r
      let phase := chartPhaseExpr c θ hθ
      let x := RationalWireExpr.mul radial.2 phase.1
      let y := RationalWireExpr.mul radial.2 phase.2
      if a = b then (radial.1, .literal 0)
      else if a = 0 then (.sub (.literal 0) x, y) else (x, y)) from rfl]
    dsimp only
    simp only [adjacentIndex_equal_iff i j h.1 h.2]
    by_cases hd : i.val = j.val
    · simp [hd, chartZeroWord, chartLiteralWord_eq_expr 0 index]
    · by_cases ha : i.val = adjacent.val
      · have hd' : adjacent.val ≠ j.val := ha ▸ hd
        simp [hd', ha, chartZeroWord, chartLiteralWord_eq_expr 0 index,
          chartBinaryWord_eq_expr index coords hcoord]
      · simp [hd, ha, chartBinaryWord_eq_expr index coords hcoord]
  · simp only [ite_eq_right h, ComplexWireExpr.real, chartZeroWord, chartOneWord]
    by_cases hEq : i = j
    · subst j
      simp [chartLiteralWord_eq_expr 0 index, chartLiteralWord_eq_expr 1 index]
    · have hne : i.val ≠ j.val := fun q => hEq (Fin.ext q)
      simp [hne, hEq, chartLiteralWord_eq_expr 0 index]

end Sandwich
