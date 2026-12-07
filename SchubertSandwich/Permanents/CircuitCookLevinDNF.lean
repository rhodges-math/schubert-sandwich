import SchubertSandwich.Permanents.CircuitCookLevinFoldIndex

/-! # Circuits for disjunctions of terms

A first pass evaluates each conjunction. A second pass disjoins those output
wires. Constants can be shared across every term and every layer.
-/

namespace Permanents

open Complexity.SAT

private def circuitConjunctions (width : ℕ) (one : Lit) :
    List (List Lit) → List CircuitGate × List Lit
  | [] => ([], [])
  | term :: rest =>
      let first := circuitAnd width one term
      let tail := circuitConjunctions (width + term.length) one rest
      (first.1 ++ tail.1, first.2 :: tail.2)

private theorem circuitConjunctions_lengths (width : ℕ) (one : Lit)
    (terms : List (List Lit)) :
    (circuitConjunctions width one terms).1.length = (terms.map List.length).sum ∧
      (circuitConjunctions width one terms).2.length = terms.length := by
  induction terms generalizing width with
  | nil => exact ⟨rfl, rfl⟩
  | cons term rest ih =>
      obtain ⟨hg, hw⟩ := ih (width + term.length)
      simp only [circuitConjunctions, List.length_append, circuitAnd_length, List.map_cons,
        List.sum_cons, List.length_cons, hg, hw, and_self]

private theorem circuitConjunctions_ordered {width : ℕ} {one : Lit} {terms : List (List Lit)}
    (hone : one.var < width) (hterms : ∀ term ∈ terms, ∀ wire ∈ term, wire.var < width) :
    let result := circuitConjunctions width one terms
    circuitGatesInOrder width result.1 ∧
      ∀ wire ∈ result.2, wire.var < width + result.1.length := by
  induction terms generalizing width with
  | nil => exact ⟨trivial, by simp [circuitConjunctions]⟩
  | cons term rest ih =>
      have h1 : one.var < width + term.length := by omega
      have hrest : ∀ term' ∈ rest, ∀ wire ∈ term', wire.var < width + term.length := by
        intro term' hm wire hw
        have hb := hterms term' (List.mem_cons_of_mem _ hm) wire hw
        omega
      have hfirst := circuitAnd_ordered hone (hterms term (List.mem_cons_self ..))
      obtain ⟨horder, houtputs⟩ := ih h1 hrest
      dsimp only [circuitConjunctions]
      constructor
      · apply circuitGatesInOrder_append hfirst.1
        rwa [circuitAnd_length]
      · intro wire hwire
        simp only [List.mem_cons, List.length_append, circuitAnd_length] at hwire ⊢
        rcases hwire with rfl | hin
        · have h := hfirst.2
          omega
        · have h := houtputs wire hin
          omega

/-- Appending gates to an assignment preserves its original literal values. -/
theorem circuitTrace_preserves_lit (a : Assignment) (gates : List CircuitGate)
    (wire : Lit) (h : wire.var < a.length) :
    wire.eval (circuitTrace a gates) = wire.eval a := by
  apply Lit.eval_eq_of_agree
  have hb : wire.var < a.length + ([] : List CircuitGate).length := by simpa using h
  simpa only [List.nil_append, circuitTrace] using circuitTrace_append_get a [] gates hb

/-- A term on earlier wires retains its value after adding new gates. -/
theorem circuitTrace_preserves_term (a : Assignment) (gates : List CircuitGate)
    (term : List Lit) (h : ∀ wire ∈ term, wire.var < a.length) :
    term.all (Lit.eval (circuitTrace a gates)) = term.all (Lit.eval a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro hall wire hw
    exact (circuitTrace_preserves_lit a gates wire (h wire hw)).symm.trans (hall wire hw)
  · intro hall wire hw
    exact (circuitTrace_preserves_lit a gates wire (h wire hw)).trans (hall wire hw)

private theorem circuitConjunctions_eval (a : Assignment) (one : Lit)
    (terms : List (List Lit)) (hone : one.var < a.length)
    (hterms : ∀ term ∈ terms, ∀ wire ∈ term, wire.var < a.length) :
    let result := circuitConjunctions a.length one terms
    result.2.map (Lit.eval (circuitTrace a result.1)) =
      terms.map fun term => one.eval a && term.all (Lit.eval a) := by
  induction terms generalizing a with
  | nil => rfl
  | cons term rest ih =>
      let first := circuitAnd a.length one term
      let a' := circuitTrace a first.1
      have hlen : a'.length = a.length + term.length := by
        rw [circuitTrace_length, circuitAnd_length]
      have h1 : one.var < a'.length := by omega
      have hrest : ∀ term' ∈ rest, ∀ wire ∈ term', wire.var < a'.length := by
        intro term' hm wire hw
        have hb := hterms term' (List.mem_cons_of_mem _ hm) wire hw
        omega
      have ih' := ih a' h1 hrest
      have hterm := hterms term (List.mem_cons_self ..)
      have houtput : first.2.var < a.length + first.1.length := by
        rw [circuitAnd_length]
        exact (circuitAnd_ordered hone hterm).2
      let tail := circuitConjunctions a'.length one rest
      dsimp only [circuitConjunctions]
      rw [← hlen]
      change (first.2 :: tail.2).map (Lit.eval (circuitTrace a (first.1 ++ tail.1))) =
        (term :: rest).map (fun t => one.eval a && t.all (Lit.eval a))
      rw [List.map_cons, List.map_cons]
      congr 1
      · calc
          _ = first.2.eval a' := Lit.eval_eq_of_agree _ _ _
            (circuitTrace_append_get a first.1 tail.1 houtput)
          _ = (one.eval a && term.all (Lit.eval a)) := circuitAnd_eval a one term hterm
      · rw [circuitTrace_append]
        change tail.2.map (Lit.eval (circuitTrace a' tail.1)) = _
        rw [ih']
        apply List.map_congr_left
        intro t ht
        rw [circuitTrace_preserves_lit a first.1 one hone,
          circuitTrace_preserves_term a first.1 t (hterms t (List.mem_cons_of_mem _ ht))]

/-- Compile a disjunction of conjunctions of old literals, using two shared constant wires. -/
def circuitDNF (width : ℕ) (one zero : Lit) (terms : List (List Lit)) :
    List CircuitGate × Lit :=
  let pass := circuitConjunctions width one terms
  let result := circuitOr (width + pass.1.length) zero pass.2
  (pass.1 ++ result.1, result.2)

/-- The circuit's gate count is the total term lengths plus the number of terms. -/
theorem circuitDNF_length (width : ℕ) (one zero : Lit) (terms : List (List Lit)) :
    (circuitDNF width one zero terms).1.length = (terms.map List.length).sum + terms.length := by
  obtain ⟨hp, hw⟩ := circuitConjunctions_lengths width one terms
  simp only [circuitDNF, List.length_append, circuitOr_length, hp, hw]

/-- All gates and the final wire refer to in-range circuit positions. -/
theorem circuitDNF_ordered {width : ℕ} {one zero : Lit} {terms : List (List Lit)}
    (hone : one.var < width) (hzero : zero.var < width)
    (hterms : ∀ term ∈ terms, ∀ wire ∈ term, wire.var < width) :
    let result := circuitDNF width one zero terms
    circuitGatesInOrder width result.1 ∧ result.2.var < width + result.1.length := by
  let pass := circuitConjunctions width one terms
  obtain ⟨hp, hw⟩ := circuitConjunctions_ordered hone hterms
  have hz : zero.var < width + pass.1.length := by omega
  obtain ⟨hq, ho⟩ := circuitOr_ordered hz hw
  constructor
  · exact circuitGatesInOrder_append hp hq
  · dsimp only [circuitDNF]
    rw [List.length_append, circuitOr_length]
    simpa only [Nat.add_assoc] using ho

/-- Evaluation of the compiled gates agrees with the original Boolean formula. -/
theorem circuitDNF_eval (a : Assignment) {one zero : Lit} (terms : List (List Lit))
    (hone : one.var < a.length) (hzero : zero.var < a.length)
    (htrue : one.eval a = true) (hfalse : zero.eval a = false)
    (hterms : ∀ term ∈ terms, ∀ wire ∈ term, wire.var < a.length) :
    let result := circuitDNF a.length one zero terms
    result.2.eval (circuitTrace a result.1) =
      terms.any fun term => term.all (Lit.eval a) := by
  let pass := circuitConjunctions a.length one terms
  let a' := circuitTrace a pass.1
  obtain ⟨_, hout⟩ := circuitConjunctions_ordered hone hterms
  have hlen : a'.length = a.length + pass.1.length := circuitTrace_length _ _
  have hout' : ∀ wire ∈ pass.2, wire.var < a'.length := by
    rwa [hlen]
  have hvals := circuitConjunctions_eval a one terms hone hterms
  change pass.2.map (Lit.eval a') = _ at hvals
  simp only [htrue, Bool.true_and] at hvals
  change (circuitOr (a.length + pass.1.length) zero pass.2).2.eval
    (circuitTrace a (pass.1 ++ (circuitOr (a.length + pass.1.length) zero pass.2).1)) = _
  rw [circuitTrace_append, ← hlen, circuitOr_eval _ _ _ hout',
    circuitTrace_preserves_lit a pass.1 zero hzero, hfalse, Bool.false_or]
  simpa only [List.any_map, Function.comp_def, id_eq] using
    congrArg (fun values => values.any id) hvals

private theorem circuitConjunctions_uniform_length (width : ℕ) (one : Lit)
    (terms : List (List Lit)) (termWidth : ℕ)
    (hwidth : ∀ term ∈ terms, term.length = termWidth) :
    (circuitConjunctions width one terms).1.length = terms.length * termWidth := by
  have hmap : terms.map List.length = List.replicate terms.length termWidth := by
    rw [← List.map_const']
    exact List.map_congr_left hwidth
  rw [(circuitConjunctions_lengths width one terms).1, hmap, List.sum_replicate_nat]

private theorem circuitConjunctions_gate (width : ℕ) (one : Lit)
    (terms : List (List Lit)) (termWidth : ℕ)
    (hwidth : ∀ term ∈ terms, term.length = termWidth)
    (j k : ℕ) (hj : j < terms.length) (hk : k < termWidth) :
    (circuitConjunctions width one terms).1[j * termWidth + k]? =
      (circuitAnd (width + j * termWidth) one terms[j]).1[k]? := by
  induction terms generalizing width j with
  | nil => exact False.elim (Nat.not_lt_zero _ hj)
  | cons term rest ih =>
      have hterm := hwidth term (List.mem_cons_self ..)
      have hrest : ∀ row ∈ rest, row.length = termWidth :=
        fun row hr => hwidth row (List.mem_cons_of_mem _ hr)
      have hlen : (circuitAnd width one term).1.length = termWidth :=
        (circuitAnd_length width one term).trans hterm
      cases j with
      | zero =>
          simp only [circuitConjunctions, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
            List.getElem_cons_zero]
          exact List.getElem?_append_left (by rwa [hlen])
      | succ j =>
          have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
          have hright : (circuitAnd width one term).1.length ≤ j.succ * termWidth + k := by
            rw [hlen, Nat.succ_mul]
            omega
          have hsub : j.succ * termWidth + k - (circuitAnd width one term).1.length =
              j * termWidth + k := by rw [hlen, Nat.succ_mul]; omega
          simp only [circuitConjunctions, List.getElem_cons_succ]
          rw [List.getElem?_append_right hright, hsub, hterm, ih _ hrest _ hj']
          have hstart : width + termWidth + j * termWidth = width + j.succ * termWidth := by
            rw [Nat.succ_mul]
            omega
          rw [hstart]

private theorem circuitConjunctions_output (width : ℕ) (one : Lit)
    (terms : List (List Lit)) (termWidth : ℕ) (hpos : 0 < termWidth)
    (hwidth : ∀ term ∈ terms, term.length = termWidth)
    (j : ℕ) (hj : j < terms.length) :
    (circuitConjunctions width one terms).2[j]? =
      some ⟨false, width + (j + 1) * termWidth - 1⟩ := by
  induction terms generalizing width j with
  | nil => exact False.elim (Nat.not_lt_zero _ hj)
  | cons term rest ih =>
      have hterm := hwidth term (List.mem_cons_self ..)
      have hrest : ∀ row ∈ rest, row.length = termWidth :=
        fun row hr => hwidth row (List.mem_cons_of_mem _ hr)
      cases j with
      | zero =>
          simp only [circuitConjunctions, List.getElem?_cons_zero, Nat.zero_add, Nat.one_mul]
          rw [circuitAnd_output _ _ _ (hterm.symm ▸ hpos), hterm]
      | succ j =>
          simp only [circuitConjunctions, List.getElem?_cons_succ]
          rw [hterm, ih _ hrest j (Nat.lt_of_succ_lt_succ hj)]
          have heq : width + termWidth + (j + 1) * termWidth - 1 =
              width + (j.succ + 1) * termWidth - 1 := by
            simp only [Nat.add_mul, Nat.one_mul, Nat.succ_eq_add_one]
            omega
          rw [heq]

/-- A conjunction-pass index selects the corresponding input term and its next literal. -/
theorem circuitDNF_conjunction_gate (width : ℕ) (one zero : Lit)
    (terms : List (List Lit)) (termWidth : ℕ)
    (hwidth : ∀ term ∈ terms, term.length = termWidth)
    (j k : ℕ) (hj : j < terms.length) (hk : k < termWidth) :
    (circuitDNF width one zero terms).1[j * termWidth + k]? =
      (circuitAnd (width + j * termWidth) one terms[j]).1[k]? := by
  have hu := circuitConjunctions_uniform_length width one terms termWidth hwidth
  have hleft : j * termWidth + k < (circuitConjunctions width one terms).1.length := by
    rw [hu]
    calc
      j * termWidth + k < j * termWidth + termWidth := Nat.add_lt_add_left hk _
      _ = (j + 1) * termWidth := (Nat.succ_mul j termWidth).symm
      _ ≤ terms.length * termWidth := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
  rw [circuitDNF, List.getElem?_append_left hleft]
  exact circuitConjunctions_gate width one terms termWidth hwidth j k hj hk

/-- A disjunction-pass index reads one conjunction output and the preceding OR value. -/
theorem circuitDNF_disjunction_gate (width : ℕ) (one zero : Lit)
    (terms : List (List Lit)) (termWidth : ℕ) (hpos : 0 < termWidth)
    (hwidth : ∀ term ∈ terms, term.length = termWidth)
    (j : ℕ) (hj : j < terms.length) :
    (circuitDNF width one zero terms).1[terms.length * termWidth + j]? =
      some (CircuitGate.or
        (if j = 0 then zero else ⟨true, width + terms.length * termWidth + j - 1⟩)
        ⟨false, width + (j + 1) * termWidth - 1⟩) := by
  let pass := circuitConjunctions width one terms
  have hlen : pass.1.length = terms.length * termWidth :=
    circuitConjunctions_uniform_length width one terms termWidth hwidth
  have hj' : j < pass.2.length := by rw [(circuitConjunctions_lengths width one terms).2]; exact hj
  have ho : pass.2[j] = ⟨false, width + (j + 1) * termWidth - 1⟩ := by
    have h := circuitConjunctions_output width one terms termWidth hpos hwidth j hj
    change pass.2[j]? = _ at h
    rw [List.getElem?_eq_getElem hj'] at h
    exact Option.some.inj h
  have hright : pass.1.length ≤ terms.length * termWidth + j := by
    rw [hlen]
    exact Nat.le_add_right _ _
  let tail := circuitOr (width + pass.1.length) zero pass.2
  change (pass.1 ++ tail.1)[terms.length * termWidth + j]? = _
  dsimp only [tail]
  rw [List.getElem?_append_right hright, hlen, Nat.add_sub_cancel_left,
    circuitOr_gate _ _ _ _ hj', ho]

/-- Equal-width terms give a rectangular conjunction pass followed by the OR pass. -/
theorem circuitDNF_uniform_length (width : ℕ) (one zero : Lit) (terms : List (List Lit))
    (termWidth : ℕ) (hwidth : ∀ term ∈ terms, term.length = termWidth) :
    (circuitDNF width one zero terms).1.length = terms.length * termWidth + terms.length := by
  have hmap : terms.map List.length = List.replicate terms.length termWidth := by
    rw [← List.map_const']
    exact List.map_congr_left hwidth
  rw [circuitDNF_length, hmap, List.sum_replicate_nat]

/-- A nonempty disjunction uses the last positive wire of its OR pass. -/
theorem circuitDNF_uniform_output (width : ℕ) (one zero : Lit) (terms : List (List Lit))
    (termWidth : ℕ) (hwidth : ∀ term ∈ terms, term.length = termWidth) (h : 0 < terms.length) :
    (circuitDNF width one zero terms).2 =
      ⟨true, width + terms.length * termWidth + terms.length - 1⟩ := by
  let pass := circuitConjunctions width one terms
  have hlen : pass.1.length = terms.length * termWidth :=
    circuitConjunctions_uniform_length width one terms termWidth hwidth
  have hlen' : pass.2.length = terms.length := (circuitConjunctions_lengths width one terms).2
  have hp : 0 < pass.2.length := by rwa [hlen']
  change (circuitOr (width + pass.1.length) zero pass.2).2 = _
  rw [circuitOr_output _ _ _ hp, hlen, hlen']

end Permanents
