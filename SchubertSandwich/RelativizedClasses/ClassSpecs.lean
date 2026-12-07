import SchubertSandwich.RelativizedClasses.Padding
import SchubertSandwich.RelativizedClasses.Randomized

/-! # Witness-count characterizations in the polynomial classes -/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- A fixed polynomial witness budget defines the class, with zero padding for a shorter format. -/
theorem sharpP_spec :
    (∀ f : List Bool → ℕ, f ∈ SharpP ↔
      ∃ (p : Polynomial ℕ) (V : Language), V ∈ P ∧
        ∀ x, f x = ((Finset.univ : Finset (Fin (p.eval x.length) → Bool)).filter
          (fun Z => pair x (List.ofFn Z) ∈ V)).card) ∧
    (∀ (length : List Bool → ℕ) (V : Language), UnaryFn length → V ∈ P →
      (fun x => witnessCount V (length x) x) ∈ SharpP) := by
  exact ⟨fun _ => Iff.rfl, fun _ _ hlength hV =>
    mem_SharpP_of_unary_length hlength hV (fun _ => rfl)⟩

/-- Randomized counting is exact for at least two thirds of a polynomial-length seed space. -/
theorem bpSharpP_spec :
    ∀ f : List Bool → ℕ, f ∈ BPSharpP ↔
      ∃ g ∈ SharpP, ∃ q : Polynomial ℕ, ∀ x,
        2 * 2 ^ q.eval x.length ≤
          3 * ((Finset.univ : Finset (Fin (q.eval x.length) → Bool)).filter
            (fun R => g (pair x (List.ofFn R)) = f x)).card :=
  fun _ => Iff.rfl

end RelativizedClasses
