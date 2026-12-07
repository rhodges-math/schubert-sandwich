import SchubertSandwich.Permanents.ExactlyOnePairs
import Mathlib.Data.Fin.VecNotation

/-! # The two-variable disjunction constraint multigraph

The variables are ordered as X, Y, Z, P, Q, R. The signed occurrences are
listed by constraint, with the negative occurrence of Z last.
-/

namespace Permanents

/-- The four exactly-one constraints obtained from the two-variable disjunction. -/
def constraintMultigraphExampleSystem : ClauseSystem 6 4 10 where
  var := ![0, 2, 3, 1, 2, 4, 3, 4, 5, 2]
  clause := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3]
  sign := ![true, true, true, true, true, true, true, true, true, false]

/-- Both true variables extend uniquely, and both false variables do not extend. -/
theorem constraintMultigraphExample_assignments :
    constraintMultigraphExampleSystem.ExactSatisfies ![true, true, false, false, false, true] ∧
    (∀ a : Fin 6 → Bool, a 0 = true → a 1 = true →
      constraintMultigraphExampleSystem.ExactSatisfies a →
        a = ![true, true, false, false, false, true]) ∧
    (∀ a : Fin 6 → Bool, a 0 = false → a 1 = false →
      ¬ constraintMultigraphExampleSystem.ExactSatisfies a) := by
  simp only [ClauseSystem.ExactSatisfies, funext_iff]
  decide

/-- The third occurrence of Z joins its A end to D and its B end to C in the last constraint. -/
theorem constraintMultigraphExample_lastZ :
    let C := constraintMultigraphExampleSystem
    let p := C.occurrencePair 9
    p.1 = 2 ∧ p.2.val = 2 ∧
      C.orientationEndpoints 2 (.inr (.inr (.inl (9, false)))) =
        (.inr (.inl (p, false)), .inl (3, true)) ∧
      C.orientationEndpoints 2 (.inr (.inr (.inl (9, true)))) =
        (.inr (.inl (p, true)), .inl (3, false)) := by
  dsimp only
  refine ⟨rfl, ?_, rfl, rfl⟩
  rw [ClauseSystem.occurrencePair_rank]
  decide

/-- Each of the six variables occurs in the four constraints. -/
instance : IsEmpty constraintMultigraphExampleSystem.UnusedVariable where
  false := by
    rintro ⟨i, hi⟩
    fin_cases i <;> contradiction

end Permanents
