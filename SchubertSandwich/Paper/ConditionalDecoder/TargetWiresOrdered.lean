import SchubertSandwich.Paper.ConditionalDecoder.TargetReadoutSpec
import SchubertSandwich.Paper.ConditionalDecoder.TargetReadoutTable

/-! # The physical Hermitian readout and its typed saved target circuit -/

noncomputable section

namespace Sandwich

open Complexity Encodings CompactIncidence

local notation "d[" n "]" => (2 * (n * n))

/-- One labelled rational output per target coordinate. -/
def orderedTargetWires {ι : Type*} {n : ℕ} (p q : MatrixWires ι n) : LabelledWires ι (Fin d[n]) :=
  (p.merge q).nextOrdered (Equiv.refl _) (orderedTargetExpr p q)

/-- The target readout keeps its exact half coefficient. -/
def orderedTargetLiterals {ι : Type*} {n : ℕ} (p q : MatrixWires ι n)
    (hp : RationalProgramLiterals p.program) (hq : RationalProgramLiterals q.program) :
    RationalProgramLiterals (orderedTargetWires p q).program :=
  LabelledWires.nextOrderedLiterals (Equiv.refl _) (p.merge q) (orderedTargetExpr p q)
    (p.mergeLiterals q hp hq)

/-- Each published target uses one half coefficient, one sum or difference, and one
multiplication. -/
theorem orderedTargetExpr_cost {ι : Type*} {n : ℕ} (p q : MatrixWires ι n) (a : Fin d[n]) :
    (orderedTargetExpr p q a).gates ≤ 3 := by
  unfold orderedTargetExpr MatrixWireExpr.hermitianRead
  dsimp only
  split <;> exact (by decide : 3 ≤ 3)

/-- Each Hermitian scalar uses only the exact dyadic half and saved real values. -/
theorem orderedTargetExpr_valid {ι : Type*} {n : ℕ} (p q : MatrixWires ι n)
    (D : Set ((ι ⊕ Fin (p.merge q).program.size) → ℝ)) (a : Fin d[n]) :
    (orderedTargetExpr p q a).Valid D 4 := by
  have hhalf : (1 / 2 : ℚ).num.natAbs.size + (1 / 2 : ℚ).den.size ≤ 4 := by
    rw [show (1 / 2 : ℚ) = Rat.divInt 1 2 from Rat.intCast_div_eq_divInt 1 2]
    decide
  unfold orderedTargetExpr MatrixWireExpr.hermitianRead
  dsimp only
  split <;> exact ⟨hhalf, trivial, trivial⟩

/-- The physical target writer produces exactly the canonical saved program. -/
theorem chartTargetTable_spec {ι : Type*} {n : ℕ} (p q : MatrixWires ι n)
    (hp : RationalProgramLiterals p.program) (hq : RationalProgramLiterals q.program)
    (index : ι → ℕ) (coords : ℕ) (hindex : ∀ i, index i < coords) :
    chartTargetTable n coords (chartWireTable p (chartMatrixOrder n) index hp)
      (chartWireTable q (chartMatrixOrder n) index hq) =
      chartWireTable (orderedTargetWires p q) (Equiv.refl _) index (orderedTargetLiterals p
        q hp hq) := by
  unfold chartTargetTable
  rw [mergeChartWireTables_spec p q _ _ index coords hindex hp hq]
  let s := p.merge q
  let labels := ((chartMatrixOrder n).sumCongr (chartMatrixOrder n)).trans finSumFinEquiv
  let lits := p.mergeLiterals q hp hq
  let joined := chartWireTable s labels index lits
  let extended := coords + s.program.size
  let coord : ι ⊕ Fin s.program.size → ℕ := chartSegmentCoordinate coords index
  have hcount : (pairFst (pairFst joined)).length = s.program.size := by
    unfold joined chartWireTable
    rw [pairFst_pair, chartProgramWord_count]
  dsimp only [joined, s, labels, lits] at hcount
  dsimp only
  rw [hcount]
  have hfit (l : ι ⊕ Fin s.program.size) : coord l < extended := by
    cases l with
    | inl l => exact (hindex l).trans_le (Nat.le_add_right _ _)
    | inr l => exact Nat.add_lt_add_left l.isLt _
  rw [orderedBundleWord_spec (Equiv.refl (Fin d[n])) (orderedTargetExpr p q) coord extended 3 4 hfit
    Set.univ (orderedTargetExpr_valid p q Set.univ) (orderedTargetExpr_cost p q)]
  · exact extendChartWireTable_spec s labels (Equiv.refl _) index coords hindex lits
      (orderedTargetExpr p q)
  · exact chartTargetTerm_spec p q index coords hindex lits

/-- A target scalar is produced by a gate, even when the corresponding matrix entry is zero. -/
theorem orderedTargetWires_isGate {ι : Type*} {n : ℕ} (p q : MatrixWires ι n) (a : Fin d[n]) :
    ∃ j, (orderedTargetWires p q).output a = Sum.inr j := by
  have hg (i : Fin d[n]) : ∃ j, (orderedTargetExpr p q i).compile.output = Sum.inr j := by
    have hshape : ∃ a b, orderedTargetExpr p q i = RationalWireExpr.mul a b := by
      unfold orderedTargetExpr MatrixWireExpr.hermitianRead
      dsimp only
      split <;> exact ⟨_, _, rfl⟩
    obtain ⟨a, b, he⟩ := hshape
    rw [he]
    exact ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := WireBundle.compile_output_isGate (orderedTargetExpr p q) hg a
  change ∃ g, (p.merge q).program.expressionWire (orderedTargetExpr p q) a = Sum.inr g
  rw [TargetRationalProgram.expressionWire, hj]
  exact ⟨_, rfl⟩

/-- The target readout appends three real operations per reported coordinate. -/
theorem orderedTargetWires_size_le {ι : Type*} {n : ℕ} (p q : MatrixWires ι n) :
    (orderedTargetWires p q).program.size ≤ p.program.size + q.program.size + d[n] * 3 :=
  LabelledWires.nextOrdered_size_le (Equiv.refl _) _ _ (orderedTargetExpr_cost p q)

/-- The short literal and denominator bounds on both incidence matrices pass to their target. -/
theorem orderedTargetWires_valid {ι : Type*} {n : ℕ} (p q : MatrixWires ι n)
    {D : Set (ι → ℝ)} (hp : p.program.Valid D 4) (hq : q.program.Valid D 4) :
    (orderedTargetWires p q).program.Valid D 4 :=
  LabelledWires.nextOrdered_valid (Equiv.refl _) _ _ (p.merge_valid q hp hq)
    (orderedTargetExpr_valid p q _)

/-- The compound readout implements exactly the target's imaginary Hermitian coordinates. -/
theorem orderedTargetWires_eval {ι : Type*} {n : ℕ} (p q : MatrixWires ι n)
    (x : ι → ℝ) (a : Fin d[n]) :
    (orderedTargetWires p q).value x a = targetCoords (p.matrix x, q.matrix x) a := by
  unfold orderedTargetWires
  rw [LabelledWires.nextOrdered_value]
  unfold orderedTargetExpr targetCoords
  dsimp only
  split_ifs
  · rw [MatrixWireExpr.eval_hermitianRead, MatrixWires.saved_eval]
    simp only [LabelledWires.merge_value, Sum.elim_inl]
    rfl
  · rw [MatrixWireExpr.eval_hermitianRead, MatrixWires.saved_eval]
    simp only [LabelledWires.merge_value, Sum.elim_inr]
    rfl

end Sandwich
