import SchubertSandwich.RelativizedClasses.Counting

/-!
# Adaptive oracle query transcripts

Each query is computed from the input paired with the answers already received. Polynomially
many answers followed by a polynomial-time output program define relative function and language
classes, and relative counting allows queries to depend on the guessed witness.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- The answers to `rounds` adaptive queries to `oracle`, in chronological order. -/
def transcript (oracle : Language) (query : List Bool → List Bool) (x : List Bool) :
    ℕ → List Bool
  | 0 => []
  | rounds + 1 =>
      let answers := transcript oracle query x rounds
      answers ++ [decide (query (pair x answers) ∈ oracle)]

/-- Relative polynomial-time functions computed by polynomially many adaptive oracle queries. -/
def FPRel (oracle : Language) : Set (List Bool → List Bool) :=
  {f | ∃ (budget : Polynomial ℕ) (query output : List Bool → List Bool),
    query ∈ FP ∧ output ∈ FP ∧
    ∀ x, f x = output (pair x (transcript oracle query x (budget.eval x.length)))}

/-- Relative polynomial-time languages, with a single Boolean output on every input. -/
def PRel (oracle : Language) : Set Language :=
  {language | ∃ verdict : List Bool → Bool,
    (fun x => [verdict x]) ∈ FPRel oracle ∧
    ∀ x, x ∈ language ↔ verdict x = true}

/-- Polynomial witness counts whose verifier may make adaptive queries depending on the witness. -/
def SharpPRel (oracle : Language) : Set (List Bool → ℕ) :=
  {f | ∃ (p : Polynomial ℕ) (verifier : Language), verifier ∈ PRel oracle ∧
    ∀ x, f x = witnessCount verifier (p.eval x.length) x}

/-- No queries produce the empty answer transcript. -/
@[simp] theorem transcript_zero (oracle : Language) (query : List Bool → List Bool)
    (x : List Bool) : transcript oracle query x 0 = [] := rfl

/-- One further query appends the oracle's answer to the entire preceding transcript. -/
theorem transcript_succ (oracle : Language) (query : List Bool → List Bool)
    (x : List Bool) (rounds : ℕ) :
    transcript oracle query x (rounds + 1) = transcript oracle query x rounds ++
      [decide (query (pair x (transcript oracle query x rounds)) ∈ oracle)] := rfl

/-- The transcript stores exactly one answer for every query. -/
@[simp] theorem transcript_length (oracle : Language) (query : List Bool → List Bool)
    (x : List Bool) (rounds : ℕ) : (transcript oracle query x rounds).length = rounds := by
  induction rounds with
  | zero => rfl
  | succ rounds ih => simp only [transcript_succ, List.length_append, List.length_singleton, ih]

end RelativizedClasses
