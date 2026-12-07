import SchubertSandwich.Permanents.CountingCookLevinPadding
import Mathlib.Data.Fin.Tuple.Basic

/-! # Parsimonious binary OR gates for Boolean formulas

Three clauses make the fresh output variable equal to the disjunction of its two inputs.
Replacing the two inputs in a clause by this variable gives a unique extension of every
satisfying assignment.
-/

namespace Permanents

open Complexity.SAT

/-- A finite domain contains all variables used by a formula. -/
def CNFInWidth (width : ℕ) (formula : CNF) : Prop :=
  ∀ clause ∈ formula, ∀ lit ∈ clause, lit.var < width

private def negateLit (lit : Lit) : Lit := ⟨!lit.sign, lit.var⟩

private theorem negateLit_eval (a : Assignment) (lit : Lit) :
    (negateLit lit).eval a = !lit.eval a := by
  change (a.get lit.var == !lit.sign) = !(a.get lit.var == lit.sign)
  cases a.get lit.var <;> cases lit.sign <;> rfl

/-- The three clauses asserting that the fresh variable is the OR of two literals. -/
def orGateClauses (output : ℕ) (left right : Lit) : CNF :=
  [[negateLit left, ⟨true, output⟩], [negateLit right, ⟨true, output⟩],
    [left, right, ⟨false, output⟩]]

/-- Each gate mentions only its two input variables and the fresh output variable. -/
theorem orGateClauses_inWidth {n : ℕ} {left right : Lit}
    (hl : left.var < n) (hr : right.var < n) :
    CNFInWidth (n + 1) (orGateClauses n left right) := by
  intro c hc l hm
  simp only [orGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  · rcases hm with rfl | rfl
    · exact hl.trans (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self _
  · rcases hm with rfl | rfl
    · exact hr.trans (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self _
  · rcases hm with rfl | rfl | rfl
    · exact hl.trans (Nat.lt_succ_self _)
    · exact hr.trans (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self _

/-- The gate clauses force its output to the unique OR of the two input values. -/
theorem orGateClauses_eval (a : Assignment) (output : ℕ) (left right : Lit) :
    (orGateClauses output left right).eval a = true ↔
      a.get output = (left.eval a || right.eval a) := by
  simp only [orGateClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval, List.any_cons,
    List.any_nil, Bool.and_true, Bool.or_false, negateLit_eval]
  have hpos : (Lit.mk true output).eval a = a.get output := by
    change (a.get output == true) = a.get output
    cases a.get output <;> rfl
  have hneg : (Lit.mk false output).eval a = !a.get output := by
    change (a.get output == false) = !a.get output
    cases a.get output <;> rfl
  rw [hpos, hneg]
  cases a.get output <;> cases left.eval a <;> cases right.eval a <;> decide

/-- Reading an in-range index of a serialized assignment gives its Boolean value. -/
theorem assignment_get_ofFn {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    Assignment.get (List.ofFn a) i.val = a i := by
  have hi : i.val < (List.ofFn a).length := by simpa only [List.length_ofFn] using i.isLt
  simp only [Assignment.get, List.getElem?_eq_getElem hi, List.getElem_ofFn, Option.getD_some]

private theorem eval_init_lit {n : ℕ} (a : Fin (n + 1) → Bool)
    (lit : Lit) (h : lit.var < n) :
    lit.eval (List.ofFn (Fin.init a)) = lit.eval (List.ofFn a) := by
  apply Lit.eval_eq_of_agree
  let i : Fin n := ⟨lit.var, h⟩
  change Assignment.get (List.ofFn (Fin.init a)) i.val =
    Assignment.get (List.ofFn a) i.castSucc.val
  rw [assignment_get_ofFn, assignment_get_ofFn]
  rfl

private theorem eval_init_clause {n : ℕ} (a : Fin (n + 1) → Bool) (clause : Clause)
    (h : ∀ lit ∈ clause, lit.var < n) :
    clause.eval (List.ofFn (Fin.init a)) = clause.eval (List.ofFn a) := by
  induction clause with
  | nil => rfl
  | cons lit rest ih =>
    change (lit.eval (List.ofFn (Fin.init a)) || Clause.eval (List.ofFn (Fin.init a)) rest) =
      (lit.eval (List.ofFn a) || Clause.eval (List.ofFn a) rest)
    rw [eval_init_lit a lit (h lit (List.mem_cons_self ..)),
      ih (fun l hl => h l (List.mem_cons_of_mem _ hl))]

private theorem eval_init_cnf {n : ℕ} (a : Fin (n + 1) → Bool) (formula : CNF)
    (h : CNFInWidth n formula) :
    formula.eval (List.ofFn (Fin.init a)) = formula.eval (List.ofFn a) := by
  induction formula with
  | nil => rfl
  | cons clause rest ih =>
    simp only [CNF.eval_cons, eval_init_clause a clause (h clause (List.mem_cons_self ..)),
      ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

/-- Replace the first two literals of a selected clause by the new binary gate's output. -/
def orGateStep (width : ℕ) (left right : Lit) (tail : Clause) (done rest : CNF) : CNF :=
  done ++ orGateClauses width left right ++ ((⟨true, width⟩ :: tail) :: rest)

private theorem step_eval_iff {n : ℕ} {left right : Lit} {tail : Clause} {done rest : CNF}
    (h : CNFInWidth n (done ++ ((left :: right :: tail) :: rest)))
    (a : Fin (n + 1) → Bool) :
    (orGateStep n left right tail done rest).eval (List.ofFn a) = true ↔
      a (Fin.last n) = (left.eval (List.ofFn (Fin.init a)) ||
        right.eval (List.ofFn (Fin.init a))) ∧
      CNF.eval (List.ofFn (Fin.init a)) (done ++ ((left :: right :: tail) :: rest)) = true := by
  have hp : CNFInWidth n done := fun c hc => h c (List.mem_append_left _ hc)
  have hr : CNFInWidth n rest := fun c hc =>
    h c (List.mem_append_right _ (List.mem_cons_of_mem _ hc))
  have hc : ∀ lit ∈ (left :: right :: tail), lit.var < n :=
    h _ (List.mem_append_right _ (List.mem_cons_self ..))
  have htail : ∀ lit ∈ tail, lit.var < n := fun lit hm =>
    hc lit (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have hleft := eval_init_lit a left (hc left (List.mem_cons_self ..))
  have hright := eval_init_lit a right
    (hc right (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hout : Assignment.get (List.ofFn a) n = a (Fin.last n) :=
    assignment_get_ofFn a (Fin.last n)
  have hpos : (Lit.mk true n).eval (List.ofFn a) = a (Fin.last n) := by
    change (Assignment.get (List.ofFn a) n == true) = _
    rw [hout]
    cases a (Fin.last n) <;> rfl
  simp only [orGateStep, CNF.eval_append, CNF.eval_cons, Bool.and_eq_true,
    orGateClauses_eval, hout, ← eval_init_cnf a done hp, ← eval_init_cnf a rest hr]
  change ((_ ∧ _) ∧ ((_ || tail.eval (List.ofFn a)) = true ∧ _)) ↔ _
  rw [hpos, ← eval_init_clause a tail htail, ← hleft, ← hright]
  constructor
  · rintro ⟨⟨hp', ho⟩, ht, hr'⟩
    refine ⟨ho, hp', ?_, hr'⟩
    change (_ || (_ || _)) = true
    rw [← Bool.or_assoc, ← ho]
    exact ht
  · rintro ⟨ho, hp', hc', hr'⟩
    refine ⟨⟨hp', ho⟩, ?_, hr'⟩
    rw [ho, Bool.or_assoc]
    exact hc'

/-- The gate step preserves the number of satisfying assignments exactly. -/
theorem countCNF_orGateStep (n : ℕ) (left right : Lit) (tail : Clause) (done rest : CNF)
    (h : CNFInWidth n (done ++ ((left :: right :: tail) :: rest))) :
    countCNF (n + 1) (orGateStep n left right tail done rest) =
      countCNF n (done ++ ((left :: right :: tail) :: rest)) := by
  apply Fintype.card_congr
  exact {
    toFun := fun a => ⟨Fin.init a.val, ((step_eval_iff h a.val).mp a.property).2⟩
    invFun := fun a =>
      let out := left.eval (List.ofFn a.val) || right.eval (List.ofFn a.val)
      ⟨Fin.snoc a.val out, (step_eval_iff h _).mpr (by
        rw [Fin.snoc_last, Fin.init_snoc]
        exact ⟨rfl, a.property⟩)⟩
    left_inv := fun a => Subtype.ext (by
      change Fin.snoc (Fin.init a.val) _ = a.val
      rw [← ((step_eval_iff h a.val).mp a.property).1, Fin.snoc_init_self])
    right_inv := fun a => Subtype.ext (by
      change Fin.init (Fin.snoc (α := fun _ : Fin (n + 1) => Bool) a.val _) = a.val
      exact Fin.init_snoc _ _) }

end Permanents
