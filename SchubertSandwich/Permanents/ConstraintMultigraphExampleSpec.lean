import SchubertSandwich.Permanents.ConstraintMultigraphExample
import SchubertSandwich.Permanents.ExactlyOneCNFCode

/-! # The constraint multigraph of a two-variable disjunction -/

namespace Permanents

open Complexity.SAT

/-- The input clause is the disjunction of the two positive variables. -/
def constraintMultigraphExampleCNF : CNF := [[⟨true, 0⟩, ⟨true, 1⟩]]

/-- Both variables of the example lie in its declared width. -/
theorem constraintMultigraphExample_width : CNFInWidth 2 constraintMultigraphExampleCNF := by
  intro clause hclause literal hliteral
  simp only [constraintMultigraphExampleCNF, List.mem_singleton] at hclause
  subst clause
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hliteral
  rcases hliteral with rfl | rfl <;> decide

/-- The computed exactly-one conversion has the four literal constraints of the example. -/
theorem constraintMultigraphExample_formula :
    exactlyOneCNF 2 constraintMultigraphExampleCNF =
      (6, [[⟨true, 0⟩, ⟨true, 2⟩, ⟨true, 3⟩], [⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 4⟩],
        [⟨true, 3⟩, ⟨true, 4⟩, ⟨true, 5⟩], [⟨false, 2⟩]]) := rfl

private theorem exampleOccurrence_read (i : Fin 10) :
    let code := (exactlyOneCNF 2 constraintMultigraphExampleCNF).2.encode
    let system := constraintMultigraphExampleSystem
    cnfLiteralVariable code i.val = (system.var i).val ∧
      cnfLiteralSign code i.val = system.sign i ∧
      cnfLiteralClause code i.val = (system.clause i).val := by
  dsimp only
  rw [constraintMultigraphExample_formula]
  let c0 : Clause := [⟨true, 0⟩, ⟨true, 2⟩, ⟨true, 3⟩]
  let c1 : Clause := [⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 4⟩]
  let c2 : Clause := [⟨true, 3⟩, ⟨true, 4⟩, ⟨true, 5⟩]
  let c3 : Clause := [⟨false, 2⟩]
  change cnfLiteralVariable (CNF.encode [c0, c1, c2, c3]) i.val = _ ∧
    cnfLiteralSign (CNF.encode [c0, c1, c2, c3]) i.val = _ ∧
    cnfLiteralClause (CNF.encode [c0, c1, c2, c3]) i.val = _
  fin_cases i
  · exact cnfLiteralFields_encode_prefix [] [c1, c2, c3]
      [] [⟨true, 2⟩, ⟨true, 3⟩] ⟨true, 0⟩
  · exact cnfLiteralFields_encode_prefix [] [c1, c2, c3]
      [⟨true, 0⟩] [⟨true, 3⟩] ⟨true, 2⟩
  · exact cnfLiteralFields_encode_prefix [] [c1, c2, c3]
      [⟨true, 0⟩, ⟨true, 2⟩] [] ⟨true, 3⟩
  · exact cnfLiteralFields_encode_prefix [c0] [c2, c3]
      [] [⟨true, 2⟩, ⟨true, 4⟩] ⟨true, 1⟩
  · exact cnfLiteralFields_encode_prefix [c0] [c2, c3]
      [⟨true, 1⟩] [⟨true, 4⟩] ⟨true, 2⟩
  · exact cnfLiteralFields_encode_prefix [c0] [c2, c3]
      [⟨true, 1⟩, ⟨true, 2⟩] [] ⟨true, 4⟩
  · exact cnfLiteralFields_encode_prefix [c0, c1] [c3]
      [] [⟨true, 4⟩, ⟨true, 5⟩] ⟨true, 3⟩
  · exact cnfLiteralFields_encode_prefix [c0, c1] [c3]
      [⟨true, 3⟩] [⟨true, 5⟩] ⟨true, 4⟩
  · exact cnfLiteralFields_encode_prefix [c0, c1] [c3]
      [⟨true, 3⟩, ⟨true, 4⟩] [] ⟨true, 5⟩
  · exact cnfLiteralFields_encode_prefix [c0, c1, c2] []
      [] [] ⟨false, 2⟩

/-- The literal system used in the exact weighted computation is the constructed system. -/
theorem constraintMultigraphExample_system :
    exactlyOneClauseSystem 2 constraintMultigraphExampleCNF constraintMultigraphExample_width =
      constraintMultigraphExampleSystem := by
  let actual : ClauseSystem 6 4 10 :=
    exactlyOneClauseSystem 2 constraintMultigraphExampleCNF constraintMultigraphExample_width
  change actual = constraintMultigraphExampleSystem
  have extensionality {x y : ClauseSystem 6 4 10}
      (hv : x.var = y.var) (hc : x.clause = y.clause) (hs : x.sign = y.sign) : x = y := by
    cases x
    cases y
    cases hv
    cases hc
    cases hs
    rfl
  apply extensionality
  · funext i
    exact Fin.ext (exampleOccurrence_read i).1
  · funext i
    exact Fin.ext (exampleOccurrence_read i).2.2
  · funext i
    exact (exampleOccurrence_read i).2.1

/-- The gate behavior and the exact labelled orientation count of the constructed multigraph. -/
theorem constraintMultigraphExample_spec :
    let system :=
      exactlyOneClauseSystem 2 constraintMultigraphExampleCNF constraintMultigraphExample_width
    system = constraintMultigraphExampleSystem ∧
    system.ExactSatisfies ![true, true, false, false, false, true] ∧
    (∀ a : Fin 6 → Bool, a 0 = true → a 1 = true → system.ExactSatisfies a →
      a = ![true, true, false, false, false, true]) ∧
    (∀ a : Fin 6 → Bool, a 0 = false → a 1 = false → ¬system.ExactSatisfies a) ∧
    Nat.card (system.ExactOrientation 2) = 24446875 ∧
    Nat.card (system.ExactOrientation 2) % 4 = 3 := by
  dsimp only
  rw [constraintMultigraphExample_system]
  exact ⟨rfl, constraintMultigraphExample_assignments.1,
    constraintMultigraphExample_assignments.2.1, constraintMultigraphExample_assignments.2.2,
    constraintMultigraph_example⟩

end Permanents
