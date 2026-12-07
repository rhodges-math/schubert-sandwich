import SchubertSandwich.Permanents.ExactlyOneCNFBase
import Mathlib.Tactic.IntervalCases

/-! # Exactly-one gates for disjunctions

The output literal negates the AND of the negated inputs. The two input
values determine all four fresh bits.
-/

namespace Permanents

open Complexity.SAT

/-- The three exactly-one constraints for a binary disjunction. -/
def exactOrGate (n : ℕ) (x y : Lit) : CNF :=
  [[x, ⟨true, n⟩, ⟨true, n + 1⟩], [y, ⟨true, n⟩, ⟨true, n + 2⟩],
    [⟨true, n + 1⟩, ⟨true, n + 2⟩, ⟨true, n + 3⟩]]

/-- The output literal negates the first fresh bit. -/
def exactOrOutput (n : ℕ) : Lit := ⟨false, n⟩

private def exactOrBits (x y : Bool) : Assignment :=
  let z := !(x || y)
  let p := !(x || z)
  let q := !(y || z)
  [z, p, q, !(p || q)]

private theorem exactOrBits_length (x y : Bool) : (exactOrBits x y).length = 4 := rfl

private theorem gate_truth (x y z p q r : Bool) :
    ExactlyOne [x, z, p] ∧ ExactlyOne [y, z, q] ∧ ExactlyOne [p, q, r] ↔
      [z, p, q, r] = exactOrBits x y := by
  cases x <;> cases y <;> cases z <;> cases p <;> cases q <;> cases r <;>
    unfold ExactlyOne <;> decide

/-- The exactly-one AND constraints uniquely prescribe the output and auxiliary bits. -/
theorem exactlyOneAndGate_spec (x y z p q r : Bool) :
    ExactlyOne [!x, z, p] ∧ ExactlyOne [!y, z, q] ∧ ExactlyOne [p, q, r] ↔
      z = (x && y) ∧ p = (x && !y) ∧ q = (!x && y) ∧ r = (x == y) := by
  cases x <;> cases y <;> cases z <;> cases p <;> cases q <;> cases r <;>
    unfold ExactlyOne <;> decide

/-- The gate mentions only its input variables and its four fresh variables. -/
theorem exactOrGate_inWidth {n : ℕ} {x y : Lit} (hx : x.var < n) (hy : y.var < n) :
    CNFInWidth (n + 4) (exactOrGate n x y) := by
  intro c hc l hl
  simp only [exactOrGate, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;> (try dsimp only) <;> omega

private theorem positive_eval (a : Assignment) (i : ℕ) :
    (Lit.mk true i).eval a = a.get i := by
  change (a.get i == true) = a.get i
  cases a.get i <;> rfl

private theorem negative_eval (a : Assignment) (i : ℕ) :
    (Lit.mk false i).eval a = !a.get i := by
  change (a.get i == false) = !a.get i
  cases a.get i <;> rfl

/-- Reading a fresh position of an extended assignment reads the suffix. -/
theorem exactAssignment_get_suffix (a b : Assignment) (i : ℕ) :
    (a ++ b).get (a.length + i) = b.get i := by
  unfold Assignment.get
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem get_suffix_zero (a b : Assignment) :
    (a ++ b).get a.length = b.get 0 := by
  simpa only [Nat.add_zero] using exactAssignment_get_suffix a b 0

private theorem suffix_eq_four (b : Assignment) (hb : b.length = 4) :
    [b.get 0, b.get 1, b.get 2, b.get 3] = b := by
  refine List.ext_getElem (by simp [hb]) ?_
  intro i hi hj
  have hi₄ : i < 4 := by simpa only [List.length_cons, List.length_nil] using hi
  interval_cases i <;> simp [Assignment.get, List.getElem?_eq_getElem hj]

private theorem gate_append_iff (a b : Assignment) (x y : Lit)
    (hx : x.var < a.length) (hy : y.var < a.length) (hb : b.length = 4) :
    exactCNFEval (a ++ b) (exactOrGate a.length x y) ↔
      b = exactOrBits (x.eval a) (y.eval a) := by
  simp only [exactCNFEval, exactOrGate, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, List.map_cons, List.map_nil, positive_eval,
    Lit.eval_append_of_lt _ _ _ hx, Lit.eval_append_of_lt _ _ _ hy,
    exactAssignment_get_suffix, get_suffix_zero]
  rw [gate_truth, suffix_eq_four b hb]

private theorem gate_output (a : Assignment) (x y : Lit) :
    (exactOrOutput a.length).eval (a ++ exactOrBits (x.eval a) (y.eval a)) =
      (x.eval a || y.eval a) := by
  rw [exactOrOutput, negative_eval, get_suffix_zero]
  change (!(!(x.eval a || y.eval a))) = (x.eval a || y.eval a)
  exact Bool.not_not _

/-- Iterate binary disjunctions, then force the last output literal. -/
def exactDisjunction (n : ℕ) (x : Lit) : Clause → CNF
  | [] => [[x]]
  | y :: ys => exactOrGate n x y ++ exactDisjunction (n + 4) (exactOrOutput n) ys

private def exactDisjunctionBits (a : Assignment) (x : Lit) : Clause → Assignment
  | [] => []
  | y :: ys =>
    let gate := exactOrBits (x.eval a) (y.eval a)
    gate ++ exactDisjunctionBits (a ++ gate) (exactOrOutput a.length) ys

private theorem disjunctionBits_length (a : Assignment) (x : Lit) (ys : Clause) :
    (exactDisjunctionBits a x ys).length = 4 * ys.length := by
  induction ys generalizing a x with
  | nil => rfl
  | cons y ys ih =>
    simp only [exactDisjunctionBits, List.length_append, exactOrBits_length, ih, List.length_cons]
    omega

private theorem unit_iff (a : Assignment) (x : Lit) :
    exactCNFEval a [[x]] ↔ x.eval a = true := by
  rw [exactCNFEval_unit, Lit.eval]
  cases a.get x.var <;> cases x.sign <;> decide

private theorem clause_eval_append (a b : Assignment) (c : Clause)
    (hc : ∀ l ∈ c, l.var < a.length) : c.eval (a ++ b) = c.eval a := by
  have h := cnfEval_append_assignment a b [c] (by
    simpa only [CNFInWidth, List.mem_singleton, forall_eq] using hc)
  simpa only [CNF.eval_cons, CNF.eval_nil, Bool.and_true] using h

private theorem disjunction_append_iff (a b : Assignment) (x : Lit) (ys : Clause)
    (hx : x.var < a.length) (hy : ∀ l ∈ ys, l.var < a.length)
    (hb : b.length = 4 * ys.length) :
    exactCNFEval (a ++ b) (exactDisjunction a.length x ys) ↔
      Clause.eval a (x :: ys) = true ∧ b = exactDisjunctionBits a x ys := by
  induction ys generalizing a b x with
  | nil =>
    have hb₀ : b = [] := List.length_eq_zero_iff.mp (by simpa using hb)
    subst b
    simp only [List.append_nil, exactDisjunction, unit_iff, exactDisjunctionBits, and_true]
    change x.eval a = true ↔ (x.eval a || false) = true
    rw [Bool.or_false]
  | cons y rest ih =>
    let p := b.take 4
    let q := b.drop 4
    let g := exactOrBits (x.eval a) (y.eval a)
    have hsplit : p ++ q = b := List.take_append_drop 4 b
    have hp : p.length = 4 := by
      simp only [p, List.length_take, hb, List.length_cons]
      omega
    have hq : q.length = 4 * rest.length := by
      simp only [q, List.length_drop, hb, List.length_cons]
      omega
    have hap : (a ++ p).length = a.length + 4 := by simp only [List.length_append, hp]
    have hyn := hy y (List.mem_cons_self ..)
    have hr (l : Lit) (hl : l ∈ rest) := hy l (List.mem_cons_of_mem _ hl)
    have hR : CNFInWidth (a ++ p).length (exactOrGate a.length x y) := by
      rw [hap]
      exact exactOrGate_inWidth hx hyn
    have hgate : exactCNFEval ((a ++ p) ++ q) (exactOrGate a.length x y) ↔ p = g := by
      rw [exactCNFEval_append_assignment _ _ _ hR]
      exact gate_append_iff a p x y hx hyn hp
    have htail := ih (a ++ p) q (exactOrOutput a.length) (by
      simp only [exactOrOutput, hap]
      omega) (fun l hl => (hr l hl).trans_le (by rw [hap]; omega)) hq
    rw [hap] at htail
    have heval (hg : p = g) :
        Clause.eval (a ++ p) (exactOrOutput a.length :: rest) =
          Clause.eval a (x :: y :: rest) := by
      change ((exactOrOutput a.length).eval (a ++ p) || Clause.eval (a ++ p) rest) =
        (x.eval a || (y.eval a || Clause.eval a rest))
      rw [clause_eval_append a p rest hr, hg, gate_output, Bool.or_assoc]
    have hbits : exactDisjunctionBits a x (y :: rest) =
        g ++ exactDisjunctionBits (a ++ g) (exactOrOutput a.length) rest := rfl
    rw [exactDisjunction, exactCNFEval_append, ← hsplit, ← List.append_assoc, hgate, htail, hbits]
    constructor
    · rintro ⟨hg, hs, hb'⟩
      exact ⟨(heval hg).symm.trans hs, congrArg₂ List.append hg (by simpa only [hg] using hb')⟩
    · rintro ⟨hA, hB⟩
      have hg : p = g := by
        have ha := congrArg (fun bits : Assignment => bits.take 4) hB
        have hp' : (p ++ q).take 4 = p := by
          simpa only [hp] using (List.take_append_length (l₁ := p) (l₂ := q))
        have hg' (tail : Assignment) : (g ++ tail).take 4 = g := by
          have hlen : g.length = 4 := exactOrBits_length ..
          simpa only [hlen] using (List.take_append_length (l₁ := g) (l₂ := tail))
        change (p ++ q).take 4 =
          (g ++ exactDisjunctionBits (a ++ g) (exactOrOutput a.length) rest).take 4 at ha
        rw [hp', hg'] at ha
        exact ha
      have hq' : q = exactDisjunctionBits (a ++ p) (exactOrOutput a.length) rest := by
        have hB' : p ++ q =
            p ++ exactDisjunctionBits (a ++ p) (exactOrOutput a.length) rest := by
          simpa only [hg] using hB
        exact List.append_cancel_left hB'
      exact ⟨hg, (heval hg).trans hA, hq'⟩

/-- An empty clause needs one contradictory variable; the other clauses use four per gate. -/
def exactDisjunctionFresh (r : ℕ) : ℕ := if r = 0 then 1 else 4 * (r - 1)

/-- Emit the contradictory units, or a disjunction chain and its final unit. -/
def exactDisjunctionClauses (n : ℕ) : Clause → CNF
  | [] => [[⟨true, n⟩], [⟨false, n⟩]]
  | x :: ys => exactDisjunction n x ys

private theorem empty_unsat (a : Assignment) (n : ℕ) :
    ¬ exactCNFEval a (exactDisjunctionClauses n []) := by
  change ¬ exactCNFEval a ([[⟨true, n⟩]] ++ [[⟨false, n⟩]])
  rw [exactCNFEval_append, exactCNFEval_unit, exactCNFEval_unit]
  exact fun h => Bool.noConfusion (h.1.symm.trans h.2)

/-- A satisfying input has a unique extension to the emitted clause. -/
theorem exactDisjunctionClauses_extend (a : Assignment) (c : Clause)
    (hc : ∀ l ∈ c, l.var < a.length) (hs : c.eval a = true) :
    ∃! bits : Assignment, bits.length = exactDisjunctionFresh c.length ∧
      exactCNFEval (a ++ bits) (exactDisjunctionClauses a.length c) := by
  cases c with
  | nil =>
    change false = true at hs
    contradiction
  | cons x ys =>
    have hx := hc x (List.mem_cons_self ..)
    have hy (l : Lit) (hl : l ∈ ys) := hc l (List.mem_cons_of_mem _ hl)
    have hf : exactDisjunctionFresh (x :: ys).length = 4 * ys.length := by
      simp [exactDisjunctionFresh]
    rw [hf]
    have hb := disjunctionBits_length a x ys
    exact ⟨exactDisjunctionBits a x ys,
      ⟨hb, (disjunction_append_iff a _ x ys hx hy hb).mpr ⟨hs, rfl⟩⟩,
      fun b h => ((disjunction_append_iff a b x ys hx hy h.1).mp h.2).2⟩

/-- Any satisfying extension witnesses the original disjunction. -/
theorem exactDisjunctionClauses_restrict (a b : Assignment) (c : Clause)
    (hc : ∀ l ∈ c, l.var < a.length) (hb : b.length = exactDisjunctionFresh c.length)
    (hs : exactCNFEval (a ++ b) (exactDisjunctionClauses a.length c)) : c.eval a = true := by
  cases c with
  | nil => exact False.elim (empty_unsat _ _ hs)
  | cons x ys =>
    have hf : exactDisjunctionFresh (x :: ys).length = 4 * ys.length := by
      simp [exactDisjunctionFresh]
    rw [hf] at hb
    exact ((disjunction_append_iff a b x ys (hc x (List.mem_cons_self ..))
      (fun l hl => hc l (List.mem_cons_of_mem _ hl)) hb).mp hs).1

private theorem disjunction_inWidth (n : ℕ) (x : Lit) (ys : Clause)
    (hx : x.var < n) (hy : ∀ l ∈ ys, l.var < n) :
    CNFInWidth (n + 4 * ys.length) (exactDisjunction n x ys) := by
  induction ys generalizing n x with
  | nil => simpa [exactDisjunction, CNFInWidth] using hx
  | cons y rest ih =>
    have hgate := exactOrGate_inWidth hx (hy y (List.mem_cons_self ..))
    have hout : (exactOrOutput n).var < n + 4 := by simp [exactOrOutput]
    have hrest (l : Lit) (hl : l ∈ rest) : l.var < n + 4 :=
      (hy l (List.mem_cons_of_mem _ hl)).trans_le (Nat.le_add_right _ _)
    intro c hc l hl
    rcases List.mem_append.mp hc with hg | hr
    · have hm := hgate c hg l hl
      simp only [List.length_cons]
      omega
    · have hm := ih (n + 4) (exactOrOutput n) hout hrest c hr l hl
      simp only [List.length_cons]
      omega

/-- The expanded clause fits the original width plus its allocated variables. -/
theorem exactDisjunctionClauses_inWidth {n : ℕ} {c : Clause}
    (h : ∀ l ∈ c, l.var < n) :
    CNFInWidth (n + exactDisjunctionFresh c.length) (exactDisjunctionClauses n c) := by
  cases c with
  | nil =>
    intro d hd l hl
    simp only [exactDisjunctionClauses, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> obtain rfl := List.mem_singleton.mp hl <;>
      exact Nat.lt_succ_self _
  | cons x ys =>
    simpa only [List.length_cons, exactDisjunctionFresh, Nat.succ_ne_zero, ite_false,
      Nat.add_sub_cancel, exactDisjunctionClauses] using
      disjunction_inWidth n x ys (h x (List.mem_cons_self ..))
        (fun l hl => h l (List.mem_cons_of_mem _ hl))

private theorem disjunction_shape (n : ℕ) (x : Lit) (ys : Clause) (c : Clause)
    (hc : c ∈ exactDisjunction n x ys) : 1 ≤ c.length ∧ c.length ≤ 3 := by
  induction ys generalizing n x with
  | nil =>
    obtain rfl := List.mem_singleton.mp hc
    change 1 ≤ 1 ∧ 1 ≤ 3
    decide
  | cons y rest ih =>
    rcases List.mem_append.mp hc with hg | hr
    · simp only [exactOrGate, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> change 1 ≤ 3 ∧ 3 ≤ 3 <;> decide
    · exact ih _ _ hr

/-- Every emitted constraint has between one and three occurrences. -/
theorem exactDisjunctionClauses_shape (n : ℕ) (c d : Clause)
    (hd : d ∈ exactDisjunctionClauses n c) : 1 ≤ d.length ∧ d.length ≤ 3 := by
  cases c with
  | nil =>
    simp only [exactDisjunctionClauses, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> change 1 ≤ 1 ∧ 1 ≤ 3 <;> decide
  | cons x ys => exact disjunction_shape n x ys d hd

/-- Every input clause emits at least one exactly-one constraint. -/
theorem exactDisjunctionClauses_nonempty (n : ℕ) (c : Clause) :
    0 < (exactDisjunctionClauses n c).length := by
  cases c with
  | nil =>
    change 0 < 2
    decide
  | cons x ys => cases ys <;> simp [exactDisjunctionClauses, exactDisjunction, exactOrGate]

private theorem exactDisjunction_length (n : ℕ) (x : Lit) (ys : Clause) :
    (exactDisjunction n x ys).length = 3 * ys.length + 1 := by
  induction ys generalizing n x with
  | nil => rfl
  | cons y ys ih =>
    simp only [exactDisjunction, List.length_append, ih, exactOrGate, List.length_cons,
      List.length_nil]
    omega

/-- At most three constraints per input literal and two additional unit constraints are needed. -/
theorem exactDisjunctionClauses_length_le (n : ℕ) (c : Clause) :
    (exactDisjunctionClauses n c).length ≤ 3 * c.length + 2 := by
  cases c with
  | nil =>
    change 2 ≤ 2
    exact le_rfl
  | cons x xs =>
    simp only [exactDisjunctionClauses, exactDisjunction_length, List.length_cons]
    omega

end Permanents
