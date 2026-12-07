import SchubertSandwich.Paper.ConditionalDecoder.OrderedLabelledWires
import SchubertSandwich.Paper.ConditionalTangentSweep

/-! # The coordinate-ordered forward derivative circuit -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets

namespace TangentSweep

/-- The primal operand uses its saved gate, in the original order. -/
def orderedValueExpr {ι : Type*} {p : TargetRationalProgram ι} {k : ℕ}
    (s : TangentSweep p k) (a : ι ⊕ Fin k) :
    RationalWireExpr (ι ⊕ Fin s.program.size) :=
  .wire (Sum.map id (s.original ∘ Fin.castLE s.steps_le) a)

/-- Input-coordinate tangents are basis constants and earlier gate tangents are pointers. -/
def orderedDerivativeExpr {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι} {k : ℕ}
    (s : TangentSweep p k) (j : ι) : ι ⊕ Fin k → RationalWireExpr (ι ⊕ Fin s.program.size)
  | .inl i => .literal (if i = j then 1 else 0)
  | .inr i => .wire (s.derivative i j)

/-- Run the chart tangent template in an explicitly numbered input direction. -/
def orderedExpression {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι} {k count : ℕ}
    (s : TangentSweep p k) (h : k < p.size) (order : ι ≃ Fin count) (j : Fin count) :
    RationalWireExpr (ι ⊕ Fin s.program.size) :=
  gateTangentExpr (p.gate ⟨k, h⟩) s.orderedValueExpr (s.orderedDerivativeExpr (order.symm j))

/-- Each direction uses at most eight local tangent gates. -/
theorem orderedExpression_cost {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι}
    {k count : ℕ}
    (s : TangentSweep p k) (h : k < p.size) (order : ι ≃ Fin count) (j : Fin count) :
    (s.orderedExpression h order j).gates ≤ 8 := by
  apply gateTangentExpr_gates_le _ _ _ (fun _ => rfl)
  rintro (a | a)
  · unfold orderedDerivativeExpr
    exact (by decide : 1 ≤ 1)
  · exact Nat.zero_le _

/-- Retain old gate addresses and append the newest row at the end of the pointer table. -/
def stepOrdered {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι} {k count : ℕ}
    (s : TangentSweep p k) (h : k < p.size) (order : ι ≃ Fin count) : TangentSweep p (k + 1) :=
  let e := s.orderedExpression h order
  ⟨h, s.program.extend e, s.program.firstGate (WireBundle.compile e).program ∘ s.original,
    Fin.lastCases (s.program.expressionWire e ∘ order) (fun i => s.program.keepWire e ∘
      s.derivative i)⟩

/-- Carry the exact rational literals with each compiled derivative stage. -/
structure WithLiterals {ι : Type*} (p : TargetRationalProgram ι) (k : ℕ) where
  /-- The arithmetic graph and saved pointers. -/
  sweep : TangentSweep p k
  /-- The rational constant at each graph node. -/
  literals : RationalProgramLiterals sweep.program

/-- The first state has the original program and no derivative pointers. -/
def withLiteralsStart {ι : Type*} {p : TargetRationalProgram ι} (lits : RationalProgramLiterals p) :
    WithLiterals p 0 :=
  ⟨⟨Nat.zero_le p.size, p, id, Fin.elim0⟩, lits⟩

/-- Extend the original literal table with the ordered tangent expressions. -/
def WithLiterals.step {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι} {k count : ℕ}
    (s : WithLiterals p k) (h : k < p.size) (order : ι ≃ Fin count) : WithLiterals p (k + 1) :=
  ⟨s.sweep.stepOrdered h order, s.literals.extend (s.sweep.orderedExpression h order)⟩

/-- Finish one row per original gate in its forward order. -/
def buildOrdered {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι} {count : ℕ}
    (lits : RationalProgramLiterals p) (order : ι ≃ Fin count) :
    (k : ℕ) → k ≤ p.size → WithLiterals p k
  | 0, _ => withLiteralsStart lits
  | k + 1, h => (buildOrdered lits order k (Nat.le_of_succ_le h)).step h order

/-- Any prefix keeps all the original arithmetic addresses unchanged. -/
theorem buildOrdered_original_val {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι}
    {count : ℕ}
    (lits : RationalProgramLiterals p) (order : ι ≃ Fin count)
    (k : ℕ) (h : k ≤ p.size) (j : Fin p.size) :
    ((buildOrdered lits order k h).sweep.original j).val = j.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact ih (Nat.le_of_succ_le h)

end TangentSweep

end Sandwich
