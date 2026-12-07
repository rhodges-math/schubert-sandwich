import SchubertSandwich.RelativizedClasses.Oracles

/-! # Counting with one oracle query

A verifier computes its query from an input and a witness. One answer and the paired
verifier input determine the decision by a polynomial-time Boolean output function.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- Languages decided by a polynomial-time query and a polynomial-time one-answer verdict. -/
def PRelOneQuery (oracle : Language) : Set Language :=
  {language | ∃ query ∈ FP, ∃ verdict : List Bool → Bool,
    (fun z => [verdict z]) ∈ FP ∧
    ∀ x, x ∈ language ↔ verdict (pair x [decide (query x ∈ oracle)]) = true}

/-- Witness counts for a verifier making at most one oracle query on each input. -/
def SharpPRelOneQuery (oracle : Language) : Set (List Bool → ℕ) :=
  {f | ∃ (p : Polynomial ℕ) (verifier : Language), verifier ∈ PRelOneQuery oracle ∧
    ∀ x, f x = witnessCount verifier (p.eval x.length) x}

/-- One-answer verdicts give relative decisions with constant transcript budget one. -/
theorem PRelOneQuery_subset_PRel (oracle : Language) :
    PRelOneQuery oracle ⊆ PRel oracle := by
  rintro language ⟨query, hquery, verdict, hverdict, hcorrect⟩
  refine ⟨fun x => verdict (pair x [decide (query x ∈ oracle)]), ?_, hcorrect⟩
  refine ⟨1, query ∘ pairFst, fun z => [verdict z], mem_FP_comp pairFst_mem_FP hquery,
    hverdict, fun x => ?_⟩
  rw [Polynomial.eval_one]
  change [verdict (pair x [decide (query x ∈ oracle)])] =
    [verdict (pair x [decide ((query ∘ pairFst) (pair x []) ∈ oracle)])]
  rw [Function.comp_apply, pairFst_pair]

/-- A one-query witness count is a relative polynomial witness count. -/
theorem SharpPRelOneQuery_subset_SharpPRel (oracle : Language) :
    SharpPRelOneQuery oracle ⊆ SharpPRel oracle := by
  rintro f ⟨p, verifier, hverify, hcount⟩
  exact ⟨p, verifier, PRelOneQuery_subset_PRel oracle hverify, hcount⟩

end RelativizedClasses
