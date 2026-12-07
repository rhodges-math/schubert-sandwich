import Mathlib.Order.Filter.FilterProduct
import SchubertSandwich.PolynomialSystems.Renegar

/-! # Quantifier blocks over germ fields

Finite vectors in the germ field admit simultaneous representatives. A
witness to an eventual existential predicate is selected coordinatewise.
The universal statement follows by complementing relative to the ultrafilter.
-/

namespace PolynomialSystems

open Filter

variable {I K : Type*}

/-- The vector of coordinate germs represented by a sequence of vectors. -/
def germCoordinates (l : Filter I) {n : ℕ} (v : I → Fin n → K) : Fin n → Germ l K :=
  fun j => ((· j) ∘ v : I → K)

/-- Interpret quantifier blocks in the given carrier, leaving one free variable. -/
def quantifyBlocksOver : (blocks : List (RealQuantifier × ℕ)) →
    ((Fin (quantifiedVariableCount blocks + 1) → K) → Prop) → K → Prop
  | [], body, x => body (fun _ => x)
  | (q, width) :: rest, body, x =>
    let Q (values : Fin width → K) := quantifyBlocksOver rest
      (fun next => body (fun j => Fin.append values next
        (Fin.cast (Nat.add_assoc width (quantifiedVariableCount rest) 1) j))) x
    match q with
    | .exists' => ∃ values, Q values
    | .forall' => ∀ values, Q values

private theorem germCoordinates_append (l : Filter I) {m n : ℕ}
    (x : I → Fin m → K) (y : I → Fin n → K) :
    germCoordinates l (fun i => Fin.append (x i) (y i)) =
      Fin.append (germCoordinates l x) (germCoordinates l y) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [germCoordinates, Function.comp_def]

private theorem eventually_exists_vectors (l : Ultrafilter I) [Nonempty K] {n : ℕ}
    (P : I → (Fin n → K) → Prop) :
    (∃ v : I → Fin n → K, ∀ᶠ i in l, P i (v i)) ↔ ∀ᶠ i in l, ∃ a, P i a := by
  constructor
  · rintro ⟨v, hv⟩
    exact hv.mono fun i hi => ⟨v i, hi⟩
  · intro h
    classical
    let v (i : I) : Fin n → K := if e : ∃ a, P i a then e.choose else Classical.choice inferInstance
    exact ⟨v, h.mono fun i hi => by simpa [v, hi] using hi.choose_spec⟩

private theorem eventually_forall_vectors (l : Ultrafilter I) [Nonempty K] {n : ℕ}
    (P : I → (Fin n → K) → Prop) :
    (∀ v : I → Fin n → K, ∀ᶠ i in l, P i (v i)) ↔ ∀ᶠ i in l, ∀ a, P i a := by
  constructor
  · intro h
    by_contra hn
    have hneg : ∀ᶠ i in l, ¬ ∀ a, P i a := Ultrafilter.eventually_not.mpr hn
    obtain ⟨v, hv⟩ := (eventually_exists_vectors l (fun i a => ¬ P i a)).mpr
      (hneg.mono fun _ hi => not_forall.mp hi)
    exact (Ultrafilter.eventually_not.mp hv) (h v)
  · intro h v
    exact h.mono fun i hi => hi (v i)

end PolynomialSystems
