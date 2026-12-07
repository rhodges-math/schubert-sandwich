import SchubertSandwich.Permanents.SignedPermanentChoices
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The two cycle-cover choices of a variable gadget

A cover chooses either the loop or the next edge at every vertex of a single directed cycle.
Bijectivity forces the choice to be constant around the cycle, including the one-vertex case.
-/

namespace Permanents

/-- A bijective selection of loops and one cyclic successor uses the same choice everywhere. -/
theorem cycleChoice_bijective_iff {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (hcycle : σ.IsCycleOn Set.univ) (choice : ι → Bool) :
    Function.Bijective (fun i => if choice i then σ i else i) ↔
      choice = (fun _ => false) ∨ choice = (fun _ => true) := by
  classical
  constructor
  · intro hbij
    by_cases htrue : ∃ i, choice i = true
    · obtain ⟨start, hstart⟩ := htrue
      have hnext : ∀ i, choice i = true → choice (σ i) = true := by
        intro i hi
        cases he : choice (σ i) with
        | false =>
          have hsame : (if choice i then σ i else i) =
              (if choice (σ i) then σ (σ i) else σ i) := by simp [hi, he]
          have hfix := hbij.1 hsame
          have h := congrArg choice hfix
          simp only [hi, he, Bool.true_eq_false] at h
        | true => rfl
      have hpow : ∀ k : ℕ, choice ((σ ^ k) start) = true := by
        intro k
        induction k with
        | zero => simpa using hstart
        | succ k ih =>
          simpa only [pow_succ', Equiv.Perm.mul_apply] using hnext ((σ ^ k) start) ih
      right
      funext i
      obtain ⟨k, hk⟩ := (hcycle.2 (Set.mem_univ start) (Set.mem_univ i)).exists_nat_pow_eq
      rw [← hk]
      exact hpow k
    · left
      funext i
      cases hi : choice i with
      | false => rfl
      | true => exact (htrue ⟨i, hi⟩).elim
  · rintro (rfl | rfl)
    · change Function.Bijective (id : ι → ι)
      exact Function.bijective_id
    · simpa only [↓reduceIte] using σ.bijective

end Permanents
