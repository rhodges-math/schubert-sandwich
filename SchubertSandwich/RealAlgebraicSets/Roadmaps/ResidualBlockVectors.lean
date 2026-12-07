import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmFormulaBlocks
import Mathlib.Algebra.BigOperators.Fin

/-! # Block coordinates for evaluation and differentiation -/

namespace PolynomialSystems

open Finset

variable {p n : ℕ}

/-- Every coordinate belongs to one of the two blocks. -/
theorem mem_originalIndex_or_prependedIndex (i : Fin (p + n)) :
    (∃ j, originalIndex p n j = i) ∨ (∃ j, prependedIndex p n j = i) := by
  induction n with
  | zero => exact Or.inl ⟨i, rfl⟩
  | succ n ih =>
    refine Fin.cases (Or.inr ⟨0, rfl⟩) (fun i' => ?_) i
    rcases ih i' with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨j, congrArg Fin.succ hj⟩
    · exact Or.inr ⟨j.succ, congrArg Fin.succ hj⟩

/-- Sum a function over the original and prepended coordinate blocks. -/
theorem sum_blockCoordinates {A : Type*} [AddCommMonoid A] (f : Fin (p + n) → A) :
    ∑ j, f j = (∑ j, f (originalIndex p n j)) + ∑ j, f (prependedIndex p n j) := by
  induction n with
  | zero => simp [originalIndex]
  | succ n ih =>
    have h := ih (fun j : Fin (p + n) => f j.succ)
    calc
      _ = f 0 + ∑ j : Fin (p + n), f j.succ := Fin.sum_univ_succ f
      _ = (∑ j, f (originalIndex p (n + 1) j)) +
          (f 0 + ∑ j : Fin n, f (prependedIndex p (n + 1) j.succ)) := by
        rw [h]
        simp only [originalIndex, prependedIndex, Fin.cons_succ, Function.comp_apply]
        ac_rfl
      _ = _ := by
        congr 1
        exact (Fin.sum_univ_succ (fun j => f (prependedIndex p (n + 1) j))).symm

/-- Two block vectors coincide if their corresponding coordinates coincide. -/
theorem eq_of_blockCoordinates {A : Type*} {u v : Fin (p + n) → A}
    (h₁ : ∀ i, u (originalIndex p n i) = v (originalIndex p n i))
    (h₂ : ∀ i, u (prependedIndex p n i) = v (prependedIndex p n i)) : u = v := by
  funext i
  rcases mem_originalIndex_or_prependedIndex i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact h₁ j
  · exact h₂ j

/-- The added block is indexed from the front of the vector. -/
@[simp] theorem val_prependedIndex (i : Fin n) : (prependedIndex p n i).val = i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases rfl (fun j => ?_) i
    change (prependedIndex p n j).val + 1 = j.val + 1
    rw [ih]

/-- Joining two consecutive blocks commutes with the canonical
reassociation of the dimension. -/
theorem prependVector_associative {A : Type*} {m : ℕ} (a : Fin m → A)
    (b : Fin p → A) (x : Fin n → A) :
    prependVector a (p + n) (prependVector b n x) ∘ Fin.cast (Nat.add_assoc m p n) =
      prependVector (prependVector a p b) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    change prependVector a (p + n) (prependVector b n (x ∘ Fin.succ))
      (Fin.cast (Nat.add_assoc m p n) j) = prependVector (prependVector a p b) n (x ∘ Fin.succ) j
    exact congrFun (ih (x ∘ Fin.succ)) j

end PolynomialSystems
