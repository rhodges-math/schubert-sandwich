import SchubertSandwich.Permanents.ExactlyOneBasics
import SchubertSandwich.Permanents.MatrixCNFGates
import SchubertSandwich.RelativizedClasses.WitnessCardinality

/-! # Finite assignments for exactly-one constraints

Clauses retain their literal occurrences. Fresh variable domains start after the explicit
input domain, so extending a formula also preserves the multiplicity of unused variables.
-/

namespace Permanents

open Complexity.SAT

/-- Each clause of a formula contains exactly one true occurrence. -/
def exactCNFEval (assignment : Assignment) (formula : CNF) : Prop :=
  ∀ clause ∈ formula, ExactlyOne (clause.map (Lit.eval assignment))

/-- Count assignments of the declared width satisfying all exactly-one constraints. -/
noncomputable def exactCNFCount (width : ℕ) (formula : CNF) : ℕ :=
  Nat.card {bits : Fin width → Bool // exactCNFEval (List.ofFn bits) formula}

/-- Conjoining two lists of exactly-one constraints requires both to hold. -/
theorem exactCNFEval_append (a : Assignment) (f g : CNF) :
    exactCNFEval a (f ++ g) ↔ exactCNFEval a f ∧ exactCNFEval a g := by
  simp only [exactCNFEval, List.mem_append, or_imp, forall_and]

/-- One positive or negative unit constraint forces its indicated variable. -/
theorem exactCNFEval_unit (a : Assignment) (l : Lit) :
    exactCNFEval a [[l]] ↔ Assignment.get a l.var = l.sign := by
  simp only [exactCNFEval, List.mem_singleton, forall_eq, List.map_cons, List.map_nil,
    ExactlyOne, truthSum, List.sum_cons, List.sum_nil, Nat.add_zero, Lit.eval]
  cases Assignment.get a l.var <;> cases l.sign <;> decide

/-- Appending fresh bits preserves the original literals in a clause. -/
theorem map_eval_append_of_bounded (a b : Assignment) (clause : Clause)
    (h : ∀ l ∈ clause, l.var < a.length) :
    clause.map (Lit.eval (a ++ b)) = clause.map (Lit.eval a) := by
  apply List.map_congr_left
  intro l hl
  exact Lit.eval_append_of_lt a b l (h l hl)

/-- Appending arbitrary fresh bits preserves old exactly-one constraints. -/
theorem exactCNFEval_append_assignment (a b : Assignment) (formula : CNF)
    (h : CNFInWidth a.length formula) :
    exactCNFEval (a ++ b) formula ↔ exactCNFEval a formula := by
  unfold exactCNFEval
  exact forall_congr' fun c => imp_congr_right fun hc => by
    rw [map_eval_append_of_bounded a b c (h c hc)]

/-- Appending fresh bits preserves the disjunctions over the original domain. -/
theorem cnfEval_append_assignment (a b : Assignment) (formula : CNF)
    (h : CNFInWidth a.length formula) :
    formula.eval (a ++ b) = formula.eval a := by
  induction formula with
  | nil => rfl
  | cons c rest ih =>
    have hc : c.eval (a ++ b) = c.eval a := by
      change (c.any (Lit.eval (a ++ b))) = c.any (Lit.eval a)
      have heq := congrArg (fun bits : List Bool => bits.any id)
        (map_eval_append_of_bounded a b c (h c (List.mem_cons_self ..)))
      simpa only [List.any_map, Function.id_comp] using heq
    rw [CNF.eval_cons, CNF.eval_cons, hc,
      ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]

/-- Exact-length list assignments are equivalent to finite indexed assignments. -/
def exactSatisfyingLists (width : ℕ) (P : Assignment → Prop) :
    {bits : Fin width → Bool // P (List.ofFn bits)} ≃
      {bits : Assignment // bits.length = width ∧ P bits} := by
  refine (Equiv.subtypeEquivRight ?_).trans
    (RelativizedClasses.exactWitnessListsEquiv width _ (fun _ h => h.1))
  intro bits
  simp only [List.length_ofFn, true_and]

end Permanents
