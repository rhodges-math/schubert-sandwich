import SchubertSandwich.RelativizedClasses.Counting

/-!
# Randomized exact counts and advice

Randomized counting requires exact equality on at least two thirds of equally likely binary
seeds. Advice is a polynomial-length string fixed by the original input length alone.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- Exact randomized counting with a polynomial-length seed and success at least two thirds. -/
def BPSharpP : Set (List Bool → ℕ) :=
  {f | ∃ g ∈ SharpP, ∃ q : Polynomial ℕ, ∀ x,
    2 * 2 ^ q.eval x.length ≤
      3 * ((Finset.univ : Finset (Fin (q.eval x.length) → Bool)).filter
        fun seed => g (pair x (List.ofFn seed)) = f x).card}

/-- Polynomial witness counts with polynomial-length advice depending only on input length. -/
def SharpPPoly : Set (List Bool → ℕ) :=
  {f | ∃ (p q : Polynomial ℕ) (advice : ℕ → List Bool) (verifier : Language),
    verifier ∈ P ∧ (∀ m, (advice m).length ≤ q.eval m) ∧
    ∀ x, f x = witnessCount verifier (p.eval x.length) (pair x (advice x.length))}

end RelativizedClasses
