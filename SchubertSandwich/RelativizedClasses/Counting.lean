import Complexitylib.Classes.P
import Mathlib.Data.Fintype.Card

/-!
# Polynomial witness counts

A counting verifier is a language in the machine-defined class `P`. Its value counts accepted
binary witnesses of one fixed polynomial length in the original input length.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- The number of length-`m` binary witnesses accepted by a verifier on input `x`. -/
def witnessCount (verifier : Language) (m : ℕ) (x : List Bool) : ℕ :=
  ((Finset.univ : Finset (Fin m → Bool)).filter
    fun witness => pair x (List.ofFn witness) ∈ verifier).card

/-- Functions counting polynomial-length binary witnesses for a polynomial-time verifier. -/
def SharpP : Set (List Bool → ℕ) :=
  {f | ∃ (p : Polynomial ℕ) (verifier : Language), verifier ∈ P ∧
    ∀ x, f x = witnessCount verifier (p.eval x.length) x}

end RelativizedClasses
