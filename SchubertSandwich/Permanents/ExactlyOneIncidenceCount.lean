import SchubertSandwich.Permanents.ExactlyOneClauseFibres
import SchubertSandwich.Permanents.ExactlyOneCNFBase

/-! # Exactly-one evaluation of flattened clauses -/

namespace Permanents

open Complexity.SAT
open scoped BigOperators Classical

/-- Each constraint arity agrees with the size of its incidence fibre. -/
theorem cnfClauseSystem_fibreCount (n : ℕ) (f : CNF) (h : CNFInWidth n f)
    (c : Fin f.length) :
    fibreCount (cnfClauseSystem n f h).clause c = f[c.val].length := by
  obtain ⟨before, after, clause, rfl, hi⟩ := cnfClause_split f c.val c.isLt
  have hget : (before ++ clause :: after)[c.val]? = some clause := by simp [← hi]
  have hc := Option.some.inj ((List.getElem?_eq_getElem c.isLt).symm.trans hget)
  rw [hc]
  convert cnfClauseSystem_fibreCount_append before after clause h using 2
  exact Fin.ext hi.symm

private theorem exact_clause_eval {n : ℕ} (before after : CNF) (clause : Clause)
    (h : CNFInWidth n (before ++ clause :: after)) (a : Fin n → Bool) :
    let f := before ++ clause :: after
    let system := cnfClauseSystem n f h
    let label : Fin f.length := ⟨before.length, by simp [f]⟩
    (∑ j, if system.clause j = label ∧ a (system.var j) = system.sign j then 1 else 0) =
      truthSum (clause.map (Lit.eval (List.ofFn a))) := by
  let f := before ++ clause :: after
  let system := cnfClauseSystem n f h
  let label : Fin f.length := ⟨before.length, by simp [f]⟩
  let e := cnfClauseFibreEquiv before after clause h
  let value (j : Fin f.flatten.length) : ℕ := if a (system.var j) = system.sign j then 1 else 0
  have hfib :
      (∑ j, if system.clause j = label ∧ a (system.var j) = system.sign j then (1 : ℕ) else 0)
        = ∑ j : {j // system.clause j = label}, value j.val := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun j => system.clause j = label)
      (fun _ => by simp) value, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : system.clause j = label <;> simp [value, hj]
  have hvalues (i : Fin clause.length) :
      value (e i).val = (clause[i.val].eval (List.ofFn a)).toNat := by
    obtain ⟨hv, hs⟩ := cnfClauseFibreEquiv_fields before after clause h i
    have hi : clause[i.val].var < n := h clause (List.mem_append_right _ (List.mem_cons_self ..))
      _ (List.getElem_mem i.isLt)
    have he : system.var (e i).val = ⟨clause[i.val].var, hi⟩ := Fin.ext hv
    change (if a (system.var (e i).val) = system.sign (e i).val then 1 else 0) = _
    rw [he, show system.sign (e i).val = clause[i.val].sign from hs]
    cases hb : Lit.eval (List.ofFn a) clause[i.val]
    · have hn := mt (finiteLiteral_value a clause[i.val] hi).mpr (by simp [hb])
      simp only [hn, ite_false, Bool.toNat_false]
    · have hy := (finiteLiteral_value a clause[i.val] hi).mp hb
      simp only [hy, ite_true, Bool.toNat_true]
  change _ = truthSum (clause.map (Lit.eval (List.ofFn a)))
  rw [hfib, ← e.sum_comp (fun j => value j.val)]
  conv_rhs =>
    rw [truthSum, ← List.ofFn_get clause, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => hvalues i

/-- Exact satisfaction is preserved by the encoded clause system, including repetitions. -/
theorem cnfClauseSystem_exactSatisfies (n : ℕ) (f : CNF) (h : CNFInWidth n f)
    (a : Fin n → Bool) :
    (cnfClauseSystem n f h).ExactSatisfies a ↔ exactCNFEval (List.ofFn a) f := by
  have hclause (c : Fin f.length) :
      ((∑ j, if (cnfClauseSystem n f h).clause j = c ∧
        a ((cnfClauseSystem n f h).var j) = (cnfClauseSystem n f h).sign j
          then (1 : ℕ) else 0) = 1) ↔
        ExactlyOne (f[c.val].map (Lit.eval (List.ofFn a))) := by
    obtain ⟨before, after, clause, rfl, hi⟩ := cnfClause_split f c.val c.isLt
    have hget : (before ++ clause :: after)[c.val]? = some clause := by simp [← hi]
    have hc := Option.some.inj ((List.getElem?_eq_getElem c.isLt).symm.trans hget)
    rw [hc, ExactlyOne]
    have cval : c = ⟨before.length, by simp⟩ := Fin.ext hi.symm
    rw [cval, exact_clause_eval before after clause h a]
  unfold ClauseSystem.ExactSatisfies exactCNFEval
  simp_rw [hclause]
  constructor
  · intro hall clause hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact hall ⟨i, hi⟩
  · exact fun hall c => hall f[c.val] (List.getElem_mem c.isLt)

/-- The exact-satisfaction count of the incidence system equals the list formula count. -/
theorem cnfClauseSystem_exactCount (n : ℕ) (f : CNF) (h : CNFInWidth n f) :
    (cnfClauseSystem n f h).exactCount = exactCNFCount n f :=
  Nat.card_congr (Equiv.subtypeEquivRight (cnfClauseSystem_exactSatisfies n f h))

end Permanents
