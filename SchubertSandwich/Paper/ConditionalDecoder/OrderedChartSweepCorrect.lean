import SchubertSandwich.Paper.ConditionalDecoder.OrderedChartSweep

/-! # Correctness of the coordinate-ordered tangent circuit -/

noncomputable section

namespace Sandwich.TangentSweep

open RealAlgebraicSets

private theorem orderedValueExpr_eval {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι}
    {k : ℕ}
    (s : TangentSweep p k) (hs : s.Correct) (x : ι → ℝ) (a : ι ⊕ Fin k) :
    (s.orderedValueExpr a).eval (Sum.elim x (s.program.eval x)) =
      Sum.elim x (p.eval x ∘ Fin.castLE s.steps_le) a := by
  cases a with
  | inl i => rfl
  | inr i => exact hs.1 x _

private theorem orderedDerivativeExpr_eval {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι}
    {k : ℕ}
    (s : TangentSweep p k) (hs : s.Correct) (x : ι → ℝ) (j : ι) (a : ι ⊕ Fin k) :
    (s.orderedDerivativeExpr j a).eval (Sum.elim x (s.program.eval x)) =
      Sum.elim (Pi.single j 1) (p.tangent x (Pi.single j 1) ∘ Fin.castLE s.steps_le) a := by
  cases a with
  | inl i =>
    by_cases hj : i = j <;> simp [orderedDerivativeExpr, RationalWireExpr.eval, hj]
  | inr i => exact hs.2 x i j

/-- The newest coordinate derivative is correct and appending it preserves the earlier ones. -/
theorem stepOrdered_correct {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι} {k count : ℕ}
    (s : TangentSweep p k) (h : k < p.size) (order : ι ≃ Fin count)
    (hs : s.Correct) : (s.stepOrdered h order).Correct := by
  refine ⟨?_, ?_⟩
  · intro x i
    let e := s.orderedExpression h order
    change (s.program.extend e).eval x (s.program.firstGate (WireBundle.compile e).program
      (s.original i)) = _
    rw [(s.program.append_eval (WireBundle.compile e).program x).1, hs.1]
  · intro x i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [stepOrdered, Fin.lastCases_last, Function.comp_apply]
      rw [TargetRationalProgram.expressionWire_value]
      unfold orderedExpression
      rw [Equiv.symm_apply_apply]
      exact gateTangentExpr_eval p x (Pi.single j 1) ⟨k, h⟩ _ _ _
        (s.orderedValueExpr_eval hs x) (s.orderedDerivativeExpr_eval hs x j)
    · simp only [stepOrdered, Fin.lastCases_castSucc, Function.comp_apply]
      rw [TargetRationalProgram.keepWire_value]
      exact hs.2 x i j

/-- The new expression has its original positive denominator squared at a division gate. -/
theorem orderedExpression_valid {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι}
    {k count : ℕ}
    (s : TangentSweep p k) (h : k < p.size) (order : ι ≃ Fin count) (j : Fin count)
    {D : Set (ι → ℝ)} (hp : p.Valid D 4) (hs : s.Correct) :
    (s.orderedExpression h order j).Valid ((fun x => Sum.elim x (s.program.eval x)) '' D) 4 := by
  unfold orderedExpression
  refine gateTangentExpr_valid (p.gate ⟨k, h⟩) s.orderedValueExpr
    (s.orderedDerivativeExpr (order.symm j)) (by decide) (fun _ => trivial) ?_ ?_
  · intro a
    cases a with
    | inl i =>
      by_cases hi : i = order.symm j
      · rw [orderedDerivativeExpr, ite_eq_left hi]
        exact (by decide : (1 : ℚ).num.natAbs.size + (1 : ℚ).den.size ≤ 4)
      · rw [orderedDerivativeExpr, ite_eq_right hi]
        exact (by decide : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size ≤ 4)
    | inr i => trivial
  · have hv := hp ⟨k, h⟩
    cases hg : p.gate ⟨k, h⟩ with
    | div a b =>
      rw [hg] at hv
      rintro _ ⟨x, hx, rfl⟩
      rw [s.orderedValueExpr_eval hs]
      exact hv x hx
    | constant r => trivial
    | add a b => trivial
    | sub a b => trivial
    | mul a b => trivial

/-- The derivative sweep always computes the requested directional derivatives. -/
theorem buildOrdered_correct {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι} {count : ℕ}
    (lits : RationalProgramLiterals p) (order : ι ≃ Fin count) (k : ℕ) (h : k ≤ p.size) :
    (buildOrdered lits order k h).sweep.Correct := by
  induction k with
  | zero => exact ⟨fun _ _ => rfl, fun _ i => Fin.elim0 i⟩
  | succ k ih => exact stepOrdered_correct _ h order (ih (Nat.le_of_succ_le h))

/-- Every compiled prefix obeys all literal and denominator conditions. -/
theorem buildOrdered_valid {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι} {count : ℕ}
    (lits : RationalProgramLiterals p) (order : ι ≃ Fin count) (k : ℕ) (h : k ≤ p.size)
    {D : Set (ι → ℝ)} (hp : p.Valid D 4) :
    (buildOrdered lits order k h).sweep.program.Valid D 4 := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    let s := (buildOrdered lits order k (Nat.le_of_succ_le h)).sweep
    change (s.program.extend (s.orderedExpression h order)).Valid D 4
    exact s.program.extend_valid _ (ih (Nat.le_of_succ_le h))
      (fun j => s.orderedExpression_valid h order j hp
        (buildOrdered_correct lits order k (Nat.le_of_succ_le h)))

end Sandwich.TangentSweep
