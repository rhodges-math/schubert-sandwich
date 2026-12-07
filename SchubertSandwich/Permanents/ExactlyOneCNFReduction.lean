import SchubertSandwich.Permanents.ExactlyOneGateStage

/-! # Parsimonious reduction to ternary exactly-one constraints -/

namespace Permanents

open Complexity.SAT

/-- The exactly-one instance, with a forced variable for the empty conjunction. -/
def exactlyOneCNF (n : ℕ) : CNF → ℕ × CNF
  | [] => (n + 1, [[⟨true, n⟩]])
  | c :: cs => exactGateStage n (c :: cs)

private theorem exactForceTrue_extension (n : ℕ) (f : CNF) (h : CNFInWidth n f) :
    AssignmentExtension n 1 (fun a => exactCNFEval a f)
      (fun a => exactCNFEval a (f ++ [[⟨true, n⟩]])) := by
  have hcond (a b : Assignment) (ha : a.length = n) :
      exactCNFEval (a ++ b) (f ++ [[⟨true, n⟩]]) ↔
        exactCNFEval a f ∧ Assignment.get b 0 = true := by
    have hn : n = a.length + 0 := by omega
    have h' : CNFInWidth a.length f := by simpa only [ha] using h
    rw [exactCNFEval_append, exactCNFEval_append_assignment _ _ _ h',
      exactCNFEval_unit]
    change (_ ∧ Assignment.get (a ++ b) n = true) ↔ _
    rw [hn, exactAssignment_get_suffix]
  refine ⟨?_, fun a b ha _ hb => ((hcond a b ha).mp hb).1⟩
  intro a ha hs
  refine ⟨[true], ⟨rfl, (hcond a [true] ha).mpr ⟨hs, rfl⟩⟩, ?_⟩
  intro b hb
  have hread := ((hcond a b ha).mp hb.2).2
  cases b with
  | nil => simp at hb
  | cons bit rest =>
    have hr : rest = [] := by
      apply List.length_eq_zero_iff.mp
      have he := hb.1
      simp only [List.length_cons] at he
      omega
    have hbit : bit = true := hread
    simp only [hr, hbit]

/-- The exactly-one conversion gives a unique fresh suffix for each satisfying assignment. -/
theorem exactlyOneCNF_extension (n : ℕ) (f : CNF) (h : CNFInWidth n f) :
    AssignmentExtension n ((exactlyOneCNF n f).1 - n)
      (fun a => f.eval a = true) (fun a => exactCNFEval a (exactlyOneCNF n f).2) := by
  cases f with
  | cons c cs => exact exactGateStage_extension n (c :: cs) h
  | nil =>
    change AssignmentExtension n (n + 1 - n) (fun a => CNF.eval a [] = true)
      (fun a => exactCNFEval a (exactlyOneCNF n []).2)
    rw [Nat.add_sub_cancel_left]
    apply (exactForceTrue_extension n [] h).congr ?_ (fun _ => Iff.rfl)
    intro a
    simp only [exactCNFEval, List.not_mem_nil, false_implies, implies_true, CNF.eval_nil]

/-- Replacing the clauses by exactly-one constraints preserves the number of assignments. -/
theorem exactlyOneCNF_count (n : ℕ) (f : CNF) (h : CNFInWidth n f) :
    exactCNFCount (exactlyOneCNF n f).1 (exactlyOneCNF n f).2 = countCNF n f := by
  have he := exactlyOneCNF_extension n f h
  let e := assignmentExtensionEquiv n ((exactlyOneCNF n f).1 - n)
    (fun a => f.eval a = true) (fun a => exactCNFEval a (exactlyOneCNF n f).2)
    he.extend he.restrict
  have hn : n ≤ (exactlyOneCNF n f).1 := by
    cases f with
    | nil => exact Nat.le_succ n
    | cons c cs => exact le_exactGateStage_width n (c :: cs)
  have hc := Nat.card_congr e.symm
  rw [Nat.add_sub_of_le hn] at hc
  unfold countCNF
  rw [← Nat.card_eq_fintype_card]
  exact hc

/-- The reduction emits at least one exactly-one constraint. -/
theorem exactlyOneCNF_constraints_pos (n : ℕ) (f : CNF) :
    0 < (exactlyOneCNF n f).2.length := by
  cases f with
  | nil => simp [exactlyOneCNF]
  | cons c cs => exact exactGateStage_nonempty n c cs

/-- A valid formula gives an instance on a positive finite domain. -/
theorem exactlyOneCNF_nonempty (n : ℕ) (f : CNF) (h : CNFInWidth n f) :
    0 < (exactlyOneCNF n f).1 ∧ 0 < (exactlyOneCNF n f).2.length := by
  refine ⟨?_, exactlyOneCNF_constraints_pos _ _⟩
  cases f with
  | nil => simp [exactlyOneCNF]
  | cons c cs =>
    by_contra hzero
    change ¬0 < (exactGateStage n (c :: cs)).1 at hzero
    have hw := le_exactGateStage_width n (c :: cs)
    have hn : n = 0 := by omega
    subst n
    cases c with
    | nil =>
      have hp := le_exactGateStage_width 1 cs
      change ¬0 < (exactGateStage 1 cs).1 at hzero
      omega
    | cons l ls =>
      have hl := h (l :: ls) (List.mem_cons_self ..) l (List.mem_cons_self ..)
      omega

/-- All output constraints have between one and three literal occurrences. -/
theorem exactlyOneCNF_shape (n : ℕ) (f : CNF) (c : Clause)
    (hc : c ∈ (exactlyOneCNF n f).2) : 1 ≤ c.length ∧ c.length ≤ 3 := by
  cases f with
  | cons l ls => exact exactGateStage_shape n (l :: ls) c hc
  | nil =>
    obtain rfl := List.mem_singleton.mp hc
    change 1 ≤ 1 ∧ 1 ≤ 3
    decide

/-- The output's declared width contains all variables used by its constraints. -/
theorem exactlyOneCNF_inWidth (n : ℕ) (f : CNF) (h : CNFInWidth n f) :
    CNFInWidth (exactlyOneCNF n f).1 (exactlyOneCNF n f).2 := by
  cases f with
  | cons c cs => exact exactGateStage_inWidth n (c :: cs) h
  | nil =>
    intro c hc l hl
    obtain rfl := List.mem_singleton.mp hc
    obtain rfl := List.mem_singleton.mp hl
    exact Nat.lt_succ_self _

end Permanents
