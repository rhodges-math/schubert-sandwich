import SchubertSandwich.SchubertPolynomials.Products.SignedCoefficientPaths

/-! # Deterministic states of a signed divided-difference path

Adding the intermediate exponent vectors and signs to a branch word gives exactly one
certificate. Adjacent states can be checked without executing a recursive expansion.
-/

namespace Sandwich

open Schubert.FinPermutation SchubertPolynomial

/-- A cumulative sign and the current natural exponents. -/
abbrev DividedPathState (n : ℕ) := Bool × (Fin n → ℕ)

/-- The transition prescribed by one adjacent divided difference and branch number. -/
def dividedPathStep {n : ℕ} (letter : AdjacentPosition n) (choice : ℕ)
    (state : DividedPathState n) : Option (DividedPathState n) :=
  if choice < monomialBranchCount letter.left letter.right state.2 then
    some (state.1 ^^ monomialBranchNegative letter.left letter.right state.2,
      monomialBranchExponents letter.left letter.right state.2 choice)
  else none

/-- A complete checkpoint trace starts at the specified state and follows every branch. -/
def DividedTraceValid {n B : ℕ} (letters : List (AdjacentPosition n))
    (choices : Fin letters.length → Fin B) (start : DividedPathState n)
    (trace : Fin (letters.length + 1) → DividedPathState n) : Prop :=
  trace 0 = start ∧ ∀ j : Fin letters.length,
    dividedPathStep letters[j.val] (choices j).val (trace j.castSucc) = some (trace j.succ)

/-- The unique checkpoint trace associated with a legal branch word, when it exists. -/
def dividedTraceOfChoices {n B : ℕ} :
    (letters : List (AdjacentPosition n)) → (Fin letters.length → Fin B) →
      DividedPathState n → Option (Fin (letters.length + 1) → DividedPathState n)
  | [], _, start => some fun _ => start
  | letter :: rest, choices, start =>
    match dividedPathStep letter (choices 0).val start with
    | none => none
    | some next => (dividedTraceOfChoices rest (fun j => choices j.succ) next).map (Fin.cons start)

private theorem dividedTraceValid_cons {n B : ℕ} (letter : AdjacentPosition n)
    (rest : List (AdjacentPosition n)) (choices : Fin (letter :: rest).length → Fin B)
    (start : DividedPathState n) (trace : Fin ((letter :: rest).length + 1) → DividedPathState n) :
    DividedTraceValid (letter :: rest) choices start trace ↔
      trace 0 = start ∧
      dividedPathStep letter (choices 0).val (trace 0) = some (trace (Fin.succ 0)) ∧
        DividedTraceValid rest (fun j => choices j.succ) (trace (Fin.succ 0)) (Fin.tail trace) := by
  constructor
  · intro h
    exact ⟨h.1, h.2 0, rfl, fun j => h.2 j.succ⟩
  · rintro ⟨hstart, hfirst, htail⟩
    refine ⟨hstart, fun j => ?_⟩
    exact Fin.cases hfirst (fun k => htail.2 k) j

/-- Local acceptance characterizes the unique trace returned by branch execution. -/
theorem dividedTraceOfChoices_iff {n B : ℕ} (letters : List (AdjacentPosition n))
    (choices : Fin letters.length → Fin B) (start : DividedPathState n)
    (trace : Fin (letters.length + 1) → DividedPathState n) :
    dividedTraceOfChoices letters choices start = some trace ↔
      DividedTraceValid letters choices start trace := by
  induction letters generalizing start with
  | nil =>
    simp only [dividedTraceOfChoices, Option.some.injEq, DividedTraceValid, List.length_nil,
      Fin.forall_fin_zero, and_true]
    constructor
    · intro h
      exact (congrFun h 0).symm
    · intro h
      funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      exact h.symm.trans (congrArg trace hi).symm
  | cons letter rest ih =>
    rw [dividedTraceValid_cons]
    constructor
    · intro h
      cases hnext : dividedPathStep letter (choices 0).val start with
      | none => simp only [dividedTraceOfChoices, hnext, reduceCtorEq] at h
      | some next =>
        cases htail : dividedTraceOfChoices rest (fun j => choices j.succ) next with
        | none =>
          simp only [dividedTraceOfChoices, hnext, htail, Option.map_none, reduceCtorEq] at h
        | some tail =>
          simp only [dividedTraceOfChoices, hnext, htail, Option.map_some, Option.some.injEq] at h
          subst trace
          have ha := (ih _ _ _).mp htail
          refine ⟨rfl, ?_, ?_⟩
          · change dividedPathStep letter (choices 0).val start = some (tail 0)
            exact hnext.trans (congrArg some ha.1.symm)
          · simpa only [Fin.cons_succ, Fin.tail_cons, ha.1] using ha
    · rintro ⟨hstart, hnext, htail⟩
      have htail' := (ih _ _ _).mpr htail
      simp only [dividedTraceOfChoices, ← hstart, hnext, htail', Option.map_some]
      rw [Fin.cons_self_tail]

/-- The sign and exponents of the last checkpoint agree with signed monomial execution. -/
theorem dividedTrace_final {n B : ℕ} (letters : List (AdjacentPosition n))
    (choices : Fin letters.length → Fin B) (start : DividedPathState n) :
    (dividedTraceOfChoices letters choices start).map (fun t => t (Fin.last letters.length)) =
      (runMonomialPath letters start.2 choices).map (fun t => (start.1 ^^ t.1, t.2)) := by
  induction letters generalizing start with
  | nil => simp [dividedTraceOfChoices, runMonomialPath]
  | cons letter rest ih =>
    by_cases hk : (choices 0).val < monomialBranchCount letter.left letter.right start.2
    · simp only [dividedTraceOfChoices, dividedPathStep, runMonomialPath, ite_eq_left hk]
      let a := monomialBranchExponents letter.left letter.right start.2 (choices 0).val
      let s := monomialBranchNegative letter.left letter.right start.2
      have hf := ih (fun j => choices j.succ) (start.1 ^^ s, a)
      cases htrace : dividedTraceOfChoices rest (fun j => choices j.succ) (start.1 ^^ s, a) with
      | none =>
        cases hrun : runMonomialPath rest a (fun j => choices j.succ) with
        | none => rfl
        | some state =>
          rw [htrace, hrun] at hf
          cases hf
      | some trace =>
        cases hrun : runMonomialPath rest a (fun j => choices j.succ) with
        | none =>
          rw [htrace, hrun] at hf
          cases hf
        | some state =>
          have he := Option.some.inj (by simpa only [htrace, hrun, Option.map_some] using hf)
          have hj : Fin.last (letter :: rest).length = (Fin.last rest.length).succ := rfl
          simp only [Option.map_some, hj, Fin.cons_succ]
          change some (trace (Fin.last rest.length)) = some
            (start.1 ^^ (s ^^ state.1), state.2)
          rw [he, Bool.xor_assoc]
    · simp only [dividedTraceOfChoices, dividedPathStep, runMonomialPath, ite_eq_right hk,
        Option.map_none]

/-- Every intermediate exponent of a legal trace stays within the initial exponent bound. -/
theorem dividedTrace_exponents_le {n B E : ℕ} (letters : List (AdjacentPosition n))
    (choices : Fin letters.length → Fin B) (start : DividedPathState n)
    (trace : Fin (letters.length + 1) → DividedPathState n)
    (h : DividedTraceValid letters choices start trace) (hb : ∀ i, start.2 i ≤ E) :
    ∀ j i, (trace j).2 i ≤ E := by
  intro j
  induction j using Fin.induction with
  | zero => rw [h.1]; exact hb
  | succ j ih =>
    have hh := h.2 j
    unfold dividedPathStep at hh
    split at hh
    next hk =>
      rw [← Option.some.inj hh]
      exact monomialBranchExponents_le _ _ _ _ hk ih
    next => contradiction

end Sandwich
