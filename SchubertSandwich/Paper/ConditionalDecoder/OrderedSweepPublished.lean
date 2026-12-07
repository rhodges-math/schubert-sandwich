import SchubertSandwich.Paper.ConditionalDecoder.OrderedChartSweepCorrect

/-! # Every computed coordinate derivative is published by a saved arithmetic gate -/

noncomputable section

namespace Sandwich.TangentSweep

open RealAlgebraicSets

private theorem orderedExpression_isGate {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι}
    {k count : ℕ}
    (s : TangentSweep p k) (h : k < p.size) (order : ι ≃ Fin count) (j : Fin count) :
    ∃ i, (s.orderedExpression h order j).compile.output = Sum.inr i := by
  unfold orderedExpression
  cases p.gate ⟨k, h⟩ <;> exact ⟨_, rfl⟩

/-- The initial and appended derivative rows only use generated gate references. -/
theorem buildOrdered_derivative_isGate {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι}
    {count : ℕ}
    (lits : RationalProgramLiterals p) (order : ι ≃ Fin count) (k : ℕ) (h : k ≤ p.size) :
    ∀ (i : Fin k) (j : ι), ∃ g, (buildOrdered lits order k h).sweep.derivative i j = Sum.inr g := by
  induction k with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ k ih =>
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · let s := (buildOrdered lits order k (Nat.le_of_succ_le h)).sweep
      let e := s.orderedExpression h order
      obtain ⟨g, hg⟩ := WireBundle.compile_output_isGate e (s.orderedExpression_isGate h order)
        (order j)
      simp only [buildOrdered, WithLiterals.step, stepOrdered, Fin.lastCases_last,
        Function.comp_apply]
      change ∃ g, s.program.expressionWire e (order j) = Sum.inr g
      rw [TargetRationalProgram.expressionWire, hg]
      exact ⟨_, rfl⟩
    · obtain ⟨g, hg⟩ := ih (Nat.le_of_succ_le h) i j
      simp only [buildOrdered, WithLiterals.step, stepOrdered, Fin.lastCases_castSucc,
        Function.comp_apply, hg]
      exact ⟨_, rfl⟩

end Sandwich.TangentSweep
