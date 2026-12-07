import SchubertSandwich.Paper.ConditionalDecoder.ChartTangentTable
import SchubertSandwich.Paper.ConditionalDecoder.ChartTangentReadSpec
import SchubertSandwich.Paper.ConditionalDecoder.OrderedChartSweepCorrect

/-! # Exact arithmetic and pointer serialization of one tangent sweep step -/

noncomputable section

namespace Sandwich.TangentSweep

open Complexity Encodings

/-- The tangent state stores all original gates followed by any generated derivative gates. -/
def WithLiterals.code {ι : Type*} {p : TargetRationalProgram ι} {k count : ℕ}
    (s : WithLiterals p k) (order : ι ≃ Fin count) : List Bool :=
  pair (chartProgramWord (fun i => (order i).val) s.literals) (chartDerivativeRows order
    s.sweep.derivative)

private theorem chartTangentStep_bundle {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι}
    {k count : ℕ} (s : WithLiterals p k) (order : ι ≃ Fin count) (h : k < p.size)
    (lits : RationalProgramLiterals p) {D : Set (ι → ℝ)} (hp : p.Valid D 4) (hc : s.sweep.Correct)
    (haddress : ∀ i, (s.sweep.original i).val = i.val) :
    let index := fun x : ι => (order x).val
    let coord : ι ⊕ Fin s.sweep.program.size → ℕ := chartSegmentCoordinate count index
    let e := s.sweep.orderedExpression h order
    let ord := Equiv.refl (Fin count)
    let literal := lits.literal ⟨k, h⟩
    chartTangentBundle count (chartArithmeticGateWord index literal (p.gate ⟨k, h⟩))
      (s.code order) =
      chartWireTable (LabelledWires.ofOrderedExpr ord e) ord coord
        (LabelledWires.ofOrderedExprLiterals ord e) := by
  let index := fun x : ι => (order x).val
  let coord : ι ⊕ Fin s.sweep.program.size → ℕ := chartSegmentCoordinate count index
  let e := s.sweep.orderedExpression h order
  let ord := Equiv.refl (Fin count)
  let gate := chartArithmeticGateWord index (lits.literal ⟨k, h⟩) (p.gate ⟨k, h⟩)
  let extended := count + s.sweep.program.size
  have haddr (a : ι ⊕ Fin s.sweep.program.size) : coord a < extended := by
    cases a with
    | inl i => exact (order i).isLt.trans_le (Nat.le_add_right _ _)
    | inr i => exact Nat.add_lt_add_left i.isLt _
  unfold chartTangentBundle
  dsimp only
  rw [WithLiterals.code, pairFst_pair, pairSnd_pair, chartProgramWord_count]
  let read (j : ℕ) := chartTangentTerm count extended j (chartDerivativeRows order
    s.sweep.derivative) gate
  change orderedBundleWord extended count 8 4 read =
    chartWireTable (LabelledWires.ofOrderedExpr ord e) ord coord
      (LabelledWires.ofOrderedExprLiterals ord e)
  apply orderedBundleWord_spec ord e coord extended 8 4 haddr
    ((fun x => Sum.elim x (s.sweep.program.eval x)) '' D)
    (fun j => s.sweep.orderedExpression_valid h order j hp hc)
    (fun j => s.sweep.orderedExpression_cost h order j) read
  intro j
  let q := order.symm j
  have hj := order.apply_symm_apply j
  have hr := chartTangentTerm_spec order s.sweep.derivative (s.sweep.original ∘ Fin.castLE
    s.sweep.steps_le)
    (fun i => haddress (Fin.castLE s.sweep.steps_le i)) q (p.gate ⟨k, h⟩) (lits.literal ⟨k, h⟩)
  dsimp only at hr
  rw [show (order q).val = j.val from congrArg Fin.val hj] at hr
  change read j.val = (e j).chartWord coord
  rw [show (e j) = gateTangentExpr (p.gate ⟨k, h⟩) s.sweep.orderedValueExpr
    (s.sweep.orderedDerivativeExpr q) by
    rfl]
  have htangent : s.sweep.orderedDerivativeExpr q =
      (Sum.elim (fun i => .literal (if i = q then 1 else 0)) fun i => .wire (s.sweep.derivative
        i q)) := by
    funext a
    cases a <;> rfl
  rw [htangent]
  exact hr

private theorem stepDerivativeRows_code {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι}
    {k count : ℕ} (s : WithLiterals p k) (order : ι ≃ Fin count) (h : k < p.size) :
    let index := fun x : ι => (order x).val
    let e := s.sweep.orderedExpression h order
    let row := bitstringListCode (List.ofFn fun j => indexedChartWire index
      (s.sweep.program.expressionWire e j))
    chartDerivativeRows order (s.step h order).sweep.derivative =
      joinBitstringTables (chartDerivativeRows order s.sweep.derivative) (bitstringListCode
        [row]) := by
  dsimp only
  unfold chartDerivativeRows
  rw [joinBitstringTables_spec, List.ofFn_succ_last]
  apply congrArg bitstringListCode
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext i
    apply congrArg bitstringListCode
    apply congrArg List.ofFn
    funext j
    simp only [WithLiterals.step, stepOrdered, Fin.lastCases_castSucc, Function.comp_apply]
    cases s.sweep.derivative i (order.symm j) <;> rfl
  · apply congrArg (fun word => [word])
    apply congrArg bitstringListCode
    apply congrArg List.ofFn
    funext j
    simp only [WithLiterals.step, stepOrdered, Fin.lastCases_last, Function.comp_apply,
      Equiv.apply_symm_apply]

/-- The step preserves the prior pointers and publishes exactly one new ordered row. -/
theorem chartTangentRow_spec {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι}
    {k count : ℕ} (s : WithLiterals p k) (order : ι ≃ Fin count) (h : k < p.size)
    (lits : RationalProgramLiterals p) {D : Set (ι → ℝ)} (hp : p.Valid D 4) (hc : s.sweep.Correct)
    (haddress : ∀ i, (s.sweep.original i).val = i.val) :
    let index := fun x : ι => (order x).val
    let gate := chartArithmeticGateWord index (lits.literal ⟨k, h⟩) (p.gate ⟨k, h⟩)
    chartTangentRow count gate (s.code order) = (s.step h order).code order := by
  let index := fun x : ι => (order x).val
  let gate := chartArithmeticGateWord index (lits.literal ⟨k, h⟩) (p.gate ⟨k, h⟩)
  let base : LabelledWires ι (Fin 0) := ⟨s.sweep.program, Fin.elim0⟩
  let e := s.sweep.orderedExpression h order
  let ord := Equiv.refl (Fin count)
  let next := base.nextOrdered ord e
  have hext (word : List Bool) :
      extendChartWireTable count (s.code order) word =
        extendChartWireTable count (chartWireTable base (Equiv.refl _) index s.literals) word := by
    unfold extendChartWireTable WithLiterals.code chartWireTable
    simp only [pairFst_pair, index]
  have hnext :
      chartTangentExtended count gate (s.code order) =
        chartWireTable next ord index (LabelledWires.nextOrderedLiterals ord base e
          s.literals) := by
    unfold chartTangentExtended
    rw [hext, chartTangentStep_bundle s order h lits hp hc haddress]
    exact extendChartWireTable_spec base (Equiv.refl _) ord index count
      (fun i => (order i).isLt) s.literals e
  change chartTangentRow count gate (s.code order) = _
  rw [chartTangentRow_eq, hnext]
  unfold WithLiterals.code chartWireTable
  simp only [pairFst_pair, pairSnd_pair]
  apply congrArg₂ pair rfl
  exact (stepDerivativeRows_code s order h).symm

end Sandwich.TangentSweep
