import SchubertSandwich.Paper.ConditionalDecoder.ChartLocalChartWords
import SchubertSandwich.Paper.ConditionalDecoder.MatrixCompileLeaves

/-! # Ordered gate tables for the chart's diagonal phases and disk factors -/

noncomputable section

namespace Sandwich

open Complexity

/-- Select a scalar word with its real-imaginary flag. -/
def scalarComponentWord (b : Bool) (w : List Bool × List Bool) : List Bool :=
  if b then w.2 else w.1

/-- A diagonal entry uses its phase and an off-diagonal entry is zero. -/
def chartDiagonalTable (n coordinates : ℕ) (phase : ℕ → List Bool × List Bool) : List Bool :=
  orderedMatrixWord n coordinates 20 fun i j b =>
    if i = j then scalarComponentWord b (phase i) else chartLiteralWord (chartRationalWord 0)

/-- Diagonal phases require only one local angle expression at each diagonal label. -/
theorem chartDiagonalTable_mem_FP {N C : List Bool → ℕ} {phase : List Bool → ℕ → List Bool
    × List Bool}
    (hn : UnaryFn N) (hc : UnaryFn C)
    (hp : ∀ {I : List Bool → ℕ}, UnaryFn I → ∀ b : Bool,
      (fun x => scalarComponentWord b (phase (Complexity.pairFst x) (I x))) ∈ FP) :
    (fun x => chartDiagonalTable (N x) (C x) (phase x)) ∈ FP := by
  apply orderedMatrixWord_mem_FP hn hc (UnaryFn.const 20)
  intro I J b hi hj
  exact FPPred.ite_mem_FP (FPPred.eq hi hj) (hp hi b)
    (constFn_mem_FP (chartLiteralWord (chartRationalWord 0)))

/-- The typed diagonal expression used by the chart phase. -/
def orderedChartDiagonal {n : ℕ} (c : TargetChart n) (θ : Fin n → Fin (2 * (n * n)))
    (hθ : ∀ i, ¬ (θ i).val < n * (n - 1)) : MatrixWireExpr c.Free n := fun i j =>
  if i = j then chartPhaseExpr c (θ i) (hθ i) else ComplexWireExpr.real 0

/-- Exact readback for the phase table in row-major order. -/
theorem chartDiagonalTable_spec {n : ℕ} (c : TargetChart n) (θ : Fin n → Fin (2 * (n * n)))
    (hθ : ∀ i, ¬ (θ i).val < n * (n - 1)) :
    let index := fun i : c.Free => (c.freeOrder i).val
    let phases := fun i => chartAngularWords c.freeCount (c.face.map (fun a => a.1.val.val)) i
    let expr := orderedChartDiagonal c θ hθ
    chartDiagonalTable n c.freeCount
      (fun i => if hi : i < n then phases (θ ⟨i, hi⟩).val (c.negative (θ ⟨i, hi⟩))
        else ([], [])) =
      chartWireTable (matrixFromExpressions expr) (chartMatrixOrder n) index
        (matrixFromExpressionsLiterals expr) := by
  dsimp only
  unfold chartDiagonalTable
  apply orderedMatrixWord_spec _ Set.univ _ _ _ (fun i => (c.freeOrder i).isLt)
  · intro i j
    unfold orderedChartDiagonal
    split
    · exact chartPhaseExpr_valid c _ _ _
    · have hz : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size ≤ 4 := by decide
      exact ⟨hz, hz⟩
  · intro i j
    unfold orderedChartDiagonal
    split
    · obtain ⟨h₁, h₂⟩ := chartPhaseExpr_gates_le c (θ i) (hθ i)
      unfold ComplexWireExpr.gates
      omega
    · exact (by decide : 2 ≤ 20)
  · intro i j b
    dsimp only
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, dite_eq_left i.isLt, chartAngularWords_spec c (θ i) (hθ i)]
      cases b <;> simp [orderedChartDiagonal, scalarComponentWord]
    · have hne : i.val ≠ j.val := fun he => h (Fin.ext he)
      cases b <;> simp [orderedChartDiagonal, h, hne, ComplexWireExpr.real] <;>
        exact chartLiteralWord_eq_expr 0 _

/-- The disk matrix uses a fixed operation template at each selected entry. -/
def chartDiskTable (n coordinates label : ℕ) (radial phase : List Bool × List Bool) : List Bool :=
  orderedMatrixWord n coordinates 64 fun i j b =>
    scalarComponentWord b (chartDiskEntryWords coordinates label i j radial phase)

/-- The local block compiler reads the four scalar input templates in polynomial time. -/
theorem chartDiskTable_mem_FP {N C L : List Bool → ℕ}
    {R P : List Bool → List Bool × List Bool}
    (hn : UnaryFn N) (hc : UnaryFn C) (hl : UnaryFn L)
    (hr : (fun x => (R x).1) ∈ FP) (hr' : (fun x => (R x).2) ∈ FP)
    (hp : (fun x => (P x).1) ∈ FP) (hp' : (fun x => (P x).2) ∈ FP) :
    (fun x => chartDiskTable (N x) (C x) (L x) (R x) (P x)) ∈ FP := by
  apply orderedMatrixWord_mem_FP hn hc (UnaryFn.const 64)
  intro I J b hi hj
  have raw := chartDiskEntryWords_mem_FP (bits_mem_FP (hc.comp pairFst_mem_FP))
    (bits_mem_FP (hl.comp pairFst_mem_FP)) (bits_mem_FP hi) (bits_mem_FP hj)
    (mem_FP_comp pairFst_mem_FP hr) (mem_FP_comp pairFst_mem_FP hr')
    (mem_FP_comp pairFst_mem_FP hp) (mem_FP_comp pairFst_mem_FP hp')
  cases b
  · simpa only [Nat.fromBitsLE_bits, Function.comp_apply, scalarComponentWord, Bool.false_eq_true,
      ite_false] using raw.1
  · simpa only [Nat.fromBitsLE_bits, Function.comp_apply, scalarComponentWord, ite_true] using raw.2

/-- The disk factor table agrees with the symbolic adjacent rotation. -/
theorem chartDiskTable_spec {n : ℕ} (c : TargetChart n) (a : Fin (n - 1))
    (r θ : Fin (2 * (n * n))) (hθ : ¬θ.val < n * (n - 1)) :
    let index := fun i : c.Free => (c.freeOrder i).val
    let face := c.face.map (fun f => (f.1.val.val, f.2))
    let radial := chartRadialWords c.freeCount face r.val
    let phase := chartAngularWords c.freeCount (c.face.map (fun f => f.1.val.val)) θ.val
      (c.negative θ)
    let A := chartDiskExpr c a r θ hθ
    chartDiskTable n c.freeCount a.val radial phase =
      chartWireTable (matrixFromExpressions A) (chartMatrixOrder n) index
        (matrixFromExpressionsLiterals A) := by
  dsimp only
  unfold chartDiskTable
  apply orderedMatrixWord_spec _ Set.univ _ _ _ (fun i => (c.freeOrder i).isLt)
    (chartDiskExpr_valid c a r θ hθ _) (chartDiskExpr_gates_le c a r θ hθ)
  intro i j b
  rw [chartRadialWords_spec, chartAngularWords_spec c θ hθ,
    chartDiskEntryWords_spec c a r θ hθ _ _ (fun z => (c.freeOrder z).isLt)]
  cases b <;> rfl

end Sandwich
