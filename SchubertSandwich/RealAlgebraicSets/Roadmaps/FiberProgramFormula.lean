import SchubertSandwich.PolynomialSystems.Roadmaps.OrderedSturmPolynomialSyntax
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRootCountFormula

/-! # Formulas for roots of parameterized coefficient programs -/

namespace PolynomialSystems

open Polynomial

namespace OrderedFieldExpr

/-- Rename the coordinates used by a field expression. -/
def rename {m n : ℕ} (index : Fin m → Fin n) : OrderedFieldExpr m → OrderedFieldExpr n
  | .coordinate i => .coordinate (index i)
  | .constant a => .constant a
  | .add u v => .add (u.rename index) (v.rename index)
  | .neg u => .neg (u.rename index)
  | .mul u v => .mul (u.rename index) (v.rename index)
  | .inv u => .inv (u.rename index)
  | .select sign u v w => .select sign (u.rename index) (v.rename index) (w.rename index)

/-- Interpretation commutes with renaming coordinates. -/
theorem eval_rename {K : Type*} [Field K] [LinearOrder K] {m n : ℕ}
    (index : Fin m → Fin n) (x : Fin n → K) (e : OrderedFieldExpr m) :
    (e.rename index).eval x = e.eval (x ∘ index) := by
  induction e <;> simp [rename, eval, *]
  next test u v w hu hv hw =>
    by_cases hz : signTestInField test (u.eval (x ∘ index))
    · have ht : signTestInField test ((u.rename index).eval x) := hu.symm ▸ hz
      rw [ite_eq_left ht, ite_eq_left hz]
    · have ht : ¬signTestInField test ((u.rename index).eval x) := hu.symm ▸ hz
      rw [ite_eq_right ht, ite_eq_right hz]

end OrderedFieldExpr

namespace CoefficientProgram

variable {m D : ℕ}

/-- Evaluate the fiber polynomial at the first coordinate. -/
def evaluateFirst (P : CoefficientProgram m D) : OrderedFieldExpr (m + 1) :=
  OrderedFieldExpr.sumRange (fun i => .mul ((P.coefficientAt i).rename Fin.succ)
    ((.coordinate 0 : OrderedFieldExpr (m + 1)).pow i)) (D + 1)

/-- The first-coordinate evaluation is the fiber polynomial evaluation. -/
theorem evaluateFirst_eval {K : Type*} [Field K] [LinearOrder K] (P : CoefficientProgram m D)
    (x : Fin m → K) (t : K) :
    P.evaluateFirst.eval (Fin.cons t x) = (P.polynomial x).eval t := by
  simp only [evaluateFirst, OrderedFieldExpr.eval_sumRange, OrderedFieldExpr.eval,
    OrderedFieldExpr.eval_rename,
    Fin.cons_zero, Fin.cons_comp_succ, OrderedFieldExpr.eval_pow, coefficientAt_eval]
  exact ((P.polynomial x).eval_eq_sum_range' (Nat.lt_succ_of_le (P.natDegree_polynomial_le x))
    t).symm

/-- A formula with the ordinate as its first coordinate tests for a root. -/
noncomputable def rootFormula (P : CoefficientProgram m D) : OrderedPolynomialFormula (m + 1) :=
  .quantifierFree (P.evaluateFirst.signFormula .eq)

/-- The root formula tests the evaluated polynomial. -/
theorem holds_rootFormula {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : CoefficientProgram m D) (x : Fin m → K) (t : K) :
    P.rootFormula.holds (Fin.cons t x) ↔ (P.polynomial x).IsRoot t := by
  change (P.evaluateFirst.signFormula .eq).holds (Fin.cons t x) ↔ _
  rw [OrderedFieldExpr.signFormula_holds, evaluateFirst_eval]
  rfl

end CoefficientProgram

end PolynomialSystems
