import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Core
import SchubertSandwich.RealAlgebraicSets.Elimination.OutputFromFreeState
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignFormulaEval

/-! # Initialize truth from the input's signed atoms -/

namespace PolynomialSystems

open MvPolynomial

/-- Read each kind of atomic comparison using the one stored sign. -/
def sampleAtomSignValue (test : SignTest) (s : SignType) : Bool :=
  match test with
  | .lt => decide (s = .neg)
  | .le => decide (s ≠ .pos)
  | .eq => decide (s = .zero)
  | .ne => decide (s ≠ .zero)
  | .ge => decide (s ≠ .neg)
  | .gt => decide (s = .pos)

/-- Evaluating a sign atom on the sign of a real number is true exactly when the atom holds at that
number. -/
theorem sampleAtomSignValue_eq_true (test : SignTest) (x : ℝ) :
    sampleAtomSignValue test (SignType.sign x) = true ↔ test.holds x := by
  cases test <;> simp only [sampleAtomSignValue, decide_eq_true_eq, SignTest.holds]
  · change SignType.sign x = (-1 : SignType) ↔ x < 0
    exact sign_eq_neg_one_iff
  · change SignType.sign x ≠ (1 : SignType) ↔ x ≤ 0
    exact sign_eq_one_iff.not.trans not_lt
  · change SignType.sign x = (0 : SignType) ↔ x = 0
    exact sign_eq_zero_iff
  · change SignType.sign x ≠ (0 : SignType) ↔ x ≠ 0
    exact sign_ne_zero
  · change SignType.sign x ≠ (-1 : SignType) ↔ 0 ≤ x
    exact sign_eq_neg_one_iff.not.trans not_lt
  · change SignType.sign x = (1 : SignType) ↔ 0 < x
    exact sign_eq_one_iff

/-- Evaluation of the input Boolean matrix starts the full sign truth induction. -/
theorem BlockState.ofInput_signTruth (input : RealQEFormula) :
    (BlockState.ofFormula input).SignTruth
      (fun row => input.formula.eval (fun i => sampleAtomSignValue (input.sign i) (row i))) := by
  intro x
  rw [SignFormula.eval_eq_true]
  apply input.formula.holds_congr
  intro i
  exact sampleAtomSignValue_eq_true (input.sign i)
    (eval₂ (Int.castRingHom ℝ) x (input.polynomial i))

end PolynomialSystems
