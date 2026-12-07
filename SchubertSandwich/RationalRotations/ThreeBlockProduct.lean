import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Star.Basic

/-! # Ordered products of three finite factor blocks

Reversing an indexed stream consisting of a tail block, a phase block and a reversed
first block gives the prescribed first/phase/tail product in any monoid.
-/

namespace RationalRotations

/-- Reversing finite indices reverses their list, including the empty list. -/
theorem ofFn_fin_rev {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn (fun i => f (Fin.rev i)) = (List.ofFn f).reverse := by
  apply List.ext_getElem (by simp)
  intro i hleft hright
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
  congr 1
  apply Fin.ext
  simp [Fin.rev]
  omega

/-- The reversed product of a three-block tuple has its exact noncommutative factor order. -/
theorem reverse_prod_append_three {M : Type*} [Monoid M] {p q r : ℕ}
    (A : Fin p → M) (B : Fin q → M) (C : Fin r → M) :
    (List.ofFn (Fin.append (Fin.append A B) (fun i => C (Fin.rev i)))).reverse.prod =
      (List.ofFn C).prod * (List.ofFn B).reverse.prod * (List.ofFn A).reverse.prod := by
  simp only [List.ofFn_fin_append, ofFn_fin_rev, List.reverse_append, List.reverse_reverse,
    List.prod_append, mul_assoc]

/-- Pointwise specifications of three stream blocks determine its reversed product directly. -/
theorem reverse_prod_three_blocks {M : Type*} [Monoid M] {p q r : ℕ}
    (f : Fin ((p + q) + r) → M) (A : Fin p → M) (B : Fin q → M) (C : Fin r → M)
    (hA : ∀ i, f (Fin.castAdd r (Fin.castAdd q i)) = A i)
    (hB : ∀ j, f (Fin.castAdd r (Fin.natAdd p j)) = B j)
    (hC : ∀ k, f (Fin.natAdd (p + q) (Fin.rev k)) = C k) :
    (List.ofFn f).reverse.prod =
      (List.ofFn C).prod * (List.ofFn B).reverse.prod * (List.ofFn A).reverse.prod := by
  have hleft (i : Fin (p + q)) : f (Fin.castAdd r i) = Fin.append A B i := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hA i
    · simpa only [Fin.append_right] using hB j
  have hf : f = Fin.append (Fin.append A B) (fun i => C (Fin.rev i)) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simpa only [Fin.append_left] using hleft i
    · simpa only [Fin.append_right, Fin.rev_rev] using hC (Fin.rev i)
  rw [hf]
  exact reverse_prod_append_three A B C

/-- Reversing the list of adjoints gives the adjoint of the ordered product. -/
theorem reverse_prod_star {M : Type*} [Monoid M] [StarMul M]
    (l : List M) : (l.map star).reverse.prod = star l.prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.reverse_cons, List.prod_append, ih]

/-- Natural block positions determine a reversed product across typed finite embeddings. -/
theorem reverse_prod_three_embedded_blocks {M : Type*} [Monoid M] {K p q r : ℕ}
    (hK : K = (p + q) + r) (f : Fin K → M)
    (eA : Fin p → Fin K) (eB : Fin q → Fin K) (eC : Fin r → Fin K)
    (hA : ∀ i, (eA i).val = i.val) (hB : ∀ j, (eB j).val = p + j.val)
    (hC : ∀ k, (eC k).val = p + q + (r - 1 - k.val)) :
    (List.ofFn f).reverse.prod =
      (List.ofFn (f ∘ eC)).prod * (List.ofFn (f ∘ eB)).reverse.prod *
        (List.ofFn (f ∘ eA)).reverse.prod := by
  subst K
  apply reverse_prod_three_blocks f (f ∘ eA) (f ∘ eB) (f ∘ eC)
  · intro i
    apply congrArg f
    apply Fin.ext
    simpa only [Fin.val_castAdd] using (hA i).symm
  · intro j
    apply congrArg f
    apply Fin.ext
    simpa only [Fin.val_castAdd, Fin.val_natAdd] using (hB j).symm
  · intro k
    apply congrArg f
    apply Fin.ext
    have hk := hC k
    simp only [Fin.val_natAdd, Fin.val_rev]
    omega

end RationalRotations
