import SchubertSandwich.Permanents.ExactAssignmentExtension
import SchubertSandwich.Permanents.ExactlyOneDisjunction
import SchubertSandwich.Permanents.ClauseBatches

/-! # Replacing disjunctions by exactly-one gates

The conversion traverses the clauses in order, allocating four variables
per gate and keeping the declared original variables.
-/

namespace Permanents

open Complexity.SAT

/-- Allocate new variables and emit the clause constraints in input order. -/
abbrev exactGateStage :=
  clauseBatches exactDisjunctionFresh exactDisjunctionClauses

private theorem gateStepExtension {n : ℕ} {done : CNF} {c : Clause} {rest : CNF}
    (hdone : CNFInWidth n done) (hpending : CNFInWidth n (c :: rest)) :
    AssignmentExtension n (exactDisjunctionFresh c.length)
      (fun a => exactCNFEval a done ∧ CNF.eval a (c :: rest) = true)
      (fun a => exactCNFEval a (done ++ exactDisjunctionClauses n c) ∧ rest.eval a = true) := by
  have hc (l : Lit) (hl : l ∈ c) : l.var < n := hpending _ (List.mem_cons_self ..) l hl
  have hr : CNFInWidth n rest := fun cl hcl => hpending cl (List.mem_cons_of_mem _ hcl)
  have constr (a b : Assignment) (ha : a.length = n) :
      (exactCNFEval (a ++ b) (done ++ exactDisjunctionClauses n c) ∧
        rest.eval (a ++ b) = true) ↔
      exactCNFEval a done ∧ exactCNFEval (a ++ b) (exactDisjunctionClauses a.length c) ∧
        rest.eval a = true := by
    have hd' : CNFInWidth a.length done := by simpa only [ha] using hdone
    have hr' : CNFInWidth a.length rest := by simpa only [ha] using hr
    rw [exactCNFEval_append, exactCNFEval_append_assignment _ _ _ hd',
      cnfEval_append_assignment _ _ _ hr', ha, and_assoc]
  refine ⟨?_, ?_⟩
  · intro a ha hh
    have hs := hh.2
    rw [CNF.eval_cons, Bool.and_eq_true] at hs
    have hc' : ∀ l ∈ c, l.var < a.length := by simpa only [ha] using hc
    obtain ⟨b, hb, huniq⟩ := exactDisjunctionClauses_extend a c hc' hs.1
    refine ⟨b, ⟨hb.1, (constr a b ha).mpr ⟨hh.1, hb.2, hs.2⟩⟩, ?_⟩
    intro other ho
    exact huniq other ⟨ho.1, ((constr a other ha).mp ho.2).2.1⟩
  · intro a b ha hb h
    obtain ⟨hd, hpat, hr'⟩ := (constr a b ha).mp h
    have hc' : ∀ l ∈ c, l.var < a.length := by simpa only [ha] using hc
    exact ⟨hd, by
      rw [CNF.eval_cons, Bool.and_eq_true]
      exact ⟨exactDisjunctionClauses_restrict a b c hc' hb hpat, hr'⟩⟩

private theorem inWidth_append {n : ℕ} {f g : CNF} (hf : CNFInWidth n f)
    (hg : CNFInWidth n g) : CNFInWidth n (f ++ g) := by
  intro c hc l hl
  exact (List.mem_append.mp hc).elim (fun h => hf c h l hl) (fun h => hg c h l hl)

/-- Processing more input clauses can only add variables to the current domain. -/
theorem le_exactGateStage_width (n : ℕ) (formula : CNF) : n ≤ (exactGateStage n formula).1 := by
  induction formula generalizing n with
  | nil => exact le_rfl
  | cons c rest ih => exact (Nat.le_add_right _ _).trans (ih (n + (exactDisjunctionFresh c.length)))

/-- The gate stage uses only original variables and fresh gate variables. -/
theorem exactGateStage_inWidth (n : ℕ) (formula : CNF) (h : CNFInWidth n formula) :
    CNFInWidth (exactGateStage n formula).1 (exactGateStage n formula).2 := by
  induction formula generalizing n with
  | nil => exact h
  | cons c rest ih =>
    let m := n + (exactDisjunctionFresh c.length)
    have hc := exactDisjunctionClauses_inWidth (h c (List.mem_cons_self ..))
    have hr : CNFInWidth m rest :=
      fun cl hcl l hl => (h cl (List.mem_cons_of_mem _ hcl) l hl).trans_le (Nat.le_add_right _ _)
    have hm := le_exactGateStage_width m rest
    exact inWidth_append (fun cl hcl l hl => (hc cl hcl l hl).trans_le hm) (ih m hr)

private theorem gateStageExtension (n : ℕ) (done pending : CNF)
    (hd : CNFInWidth n done) (hp : CNFInWidth n pending) :
    AssignmentExtension n ((exactGateStage n pending).1 - n)
      (fun a => exactCNFEval a done ∧ pending.eval a = true)
      (fun a => exactCNFEval a (done ++ (exactGateStage n pending).2)) := by
  induction pending generalizing n done with
  | nil =>
    simp only [clauseBatches, Nat.sub_self, CNF.eval_nil, and_true, List.append_nil]
    exact ⟨fun a _ h => ⟨[], ⟨rfl, by simpa only [List.append_nil] using h⟩,
      fun b hb => List.length_eq_zero_iff.mp hb.1⟩,
      fun a b _ hb h => by rwa [List.length_eq_zero_iff.mp hb, List.append_nil] at h⟩
  | cons c rest ih =>
    let f := exactDisjunctionFresh c.length
    let m := n + f
    have hnext (l : Lit) (hl : l ∈ c) := hp c (List.mem_cons_self ..) l hl
    have hd' : CNFInWidth m done :=
      fun cl hcl l hl => (hd cl hcl l hl).trans_le (Nat.le_add_right _ _)
    have hp' : CNFInWidth m rest :=
      fun cl hcl l hl => (hp cl (List.mem_cons_of_mem _ hcl) l hl).trans_le (Nat.le_add_right _ _)
    have h := (gateStepExtension hd hp).trans
      (ih m _ (inWidth_append hd' (exactDisjunctionClauses_inWidth hnext)) hp')
    have hm := le_exactGateStage_width m rest
    have hw : f + ((exactGateStage m rest).1 - m) =
        (exactGateStage n (c :: rest)).1 - n := by
      change f + ((exactGateStage m rest).1 - m) = (exactGateStage m rest).1 - n
      dsimp only [m] at hm ⊢
      omega
    change AssignmentExtension n (f + ((exactGateStage m rest).1 - m)) _ _ at h
    rw [hw] at h
    apply h.congr (fun _ => Iff.rfl)
    intro a
    change exactCNFEval a ((done ++ exactDisjunctionClauses n c) ++ (exactGateStage m rest).2) ↔
      exactCNFEval a (done ++ (exactDisjunctionClauses n c ++ (exactGateStage m rest).2))
    rw [List.append_assoc]

/-- Every satisfying assignment extends uniquely by the new gate bits. -/
theorem exactGateStage_extension (n : ℕ) (formula : CNF) (h : CNFInWidth n formula) :
    AssignmentExtension n ((exactGateStage n formula).1 - n)
      (fun a => formula.eval a = true) (fun a => exactCNFEval a (exactGateStage n formula).2) := by
  apply (gateStageExtension n [] formula (by simp [CNFInWidth]) h).congr
  · intro a
    simp only [exactCNFEval, List.not_mem_nil, false_implies, implies_true, true_and]
  · simp only [List.nil_append, implies_true]

/-- All constraints of the batch have between one and three literals. -/
theorem exactGateStage_shape (n : ℕ) (f : CNF) (c : Clause)
    (hc : c ∈ (exactGateStage n f).2) : 1 ≤ c.length ∧ c.length ≤ 3 := by
  induction f generalizing n with
  | nil => contradiction
  | cons d rest ih =>
    rcases List.mem_append.mp hc with hd | hr
    · exact exactDisjunctionClauses_shape n d c hd
    · exact ih _ hr

/-- A nonempty formula emits at least one constraint. -/
theorem exactGateStage_nonempty (n : ℕ) (c : Clause) (rest : CNF) :
    0 < (exactGateStage n (c :: rest)).2.length := by
  simp only [clauseBatches, List.length_append]
  exact Nat.lt_of_lt_of_le (exactDisjunctionClauses_nonempty n c) (Nat.le_add_right _ _)

/-- For clauses of width at most three, the number of fresh bits and constraints is linear. -/
theorem exactGateStage_linear (n : ℕ) (f : CNF) (h : CNFThree f) :
    (exactGateStage n f).1 ≤ n + 8 * f.length ∧
    (exactGateStage n f).2.length ≤ 11 * f.length := by
  induction f generalizing n with
  | nil => simp [clauseBatches]
  | cons c cs ih =>
    have hc := h c (List.mem_cons_self ..)
    have hf : exactDisjunctionFresh c.length ≤ 8 := by
      unfold exactDisjunctionFresh
      split_ifs <;> omega
    have ht := ih (n + exactDisjunctionFresh c.length) (fun d hd =>
      h d (List.mem_cons_of_mem _ hd))
    have hp := exactDisjunctionClauses_length_le n c
    change (exactGateStage (n + exactDisjunctionFresh c.length) cs).1 ≤ n + 8 * (cs.length + 1) ∧
      (exactDisjunctionClauses n c ++ (exactGateStage
        (n + exactDisjunctionFresh c.length) cs).2).length ≤ 11 * (cs.length + 1)
    rw [List.length_append]
    omega

end Permanents
