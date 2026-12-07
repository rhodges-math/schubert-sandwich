import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Weighted cycle covers with distinguished parallel edges

Each source chooses one labelled outgoing edge. The permanent is the sum of the resulting edge
weights over choices whose targets form a permutation; parallel edges retain their separate labels.
-/

namespace Permanents

open Finset

/-- Expanding labelled outgoing choices counts exactly the choices with bijective targets. -/
theorem permanent_edge_choices {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [CommSemiring R] (target : ι → κ → ι) (weight : ι → κ → R) :
    Matrix.permanent (fun i j => ∑ b, if target j b = i then weight j b else 0) =
      ∑ choice : ι → κ, if Function.Bijective (fun i => target i (choice i))
        then ∏ i, weight i (choice i) else 0 := by
  classical
  unfold Matrix.permanent
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro choice _
  simp_rw [Fintype.prod_ite_zero]
  by_cases hbij : Function.Bijective (fun i => target i (choice i))
  · let σ := Equiv.ofBijective (fun i => target i (choice i)) hbij
    rw [ite_eq_left hbij]
    rw [Finset.sum_eq_single σ]
    · simp only [σ, Equiv.ofBijective_apply, implies_true, ↓reduceIte]
    · intro τ _ hne
      have hnot : ¬∀ i, target i (choice i) = τ i := by
        intro h
        exact hne (Equiv.ext (fun i => (h i).symm))
      simp only [hnot, ↓reduceIte]
    · intro hnone
      exact (hnone (Finset.mem_univ σ)).elim
  · rw [ite_eq_right hbij]
    apply Finset.sum_eq_zero
    intro σ _
    have hnot : ¬∀ i, target i (choice i) = σ i := by
      intro h
      have heq : (fun i => target i (choice i)) = σ := funext h
      exact hbij (heq ▸ σ.bijective)
    simp only [hnot, ↓reduceIte]

end Permanents
