import SchubertSandwich.FlagVarieties.TypeA.Permutations.ColumnPieri
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-! # Counting sequences of column endpoints

Removing the first cut records its next permutation and the remaining
endpoint sequence. This decomposition gives the finite counting recurrence
for products of the zero-one column multiplication matrices.
-/

namespace Schubert.FinPermutation

open scoped Classical BigOperators

/-- A nonempty column sequence is its first endpoint together with its remaining sequence. -/
def columnPieriSequenceConsEquiv {n : ℕ} (cut : Fin (n - 1))
    (cuts : List (Fin (n - 1))) (u w : Equiv.Perm (Fin n)) :
    ColumnPieriSequence (cut :: cuts) u w ≃
      Σ y : {y : Equiv.Perm (Fin n) // ColumnPieriStep cut u y},
        ColumnPieriSequence cuts y.val w where
  toFun q :=
    ⟨⟨q.val (0 : Fin (cuts.length + 1)).succ, by
        have h := q.property.2.2 (0 : Fin (cuts.length + 1))
        simpa only [List.get_cons_zero, Fin.castSucc_zero, q.property.1] using h⟩,
      ⟨fun j => q.val j.succ, rfl, by
        change q.val (Fin.last (cuts.length + 1)) = w
        exact q.property.2.1,
        by
          intro j
          simpa only [List.get_cons_succ', Fin.castSucc_succ] using q.property.2.2 j.succ⟩⟩
  invFun p :=
    ⟨Fin.cons u p.2.val, rfl, by
      change p.2.val (Fin.last cuts.length) = w
      exact p.2.property.2.1,
      by
        intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · change ColumnPieriStep cut u (p.2.val 0)
          rw [p.2.property.1]
          exact p.1.property
        · change ColumnPieriStep (cuts.get k) (p.2.val k.castSucc) (p.2.val k.succ)
          exact p.2.property.2.2 k⟩
  left_inv q := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact q.property.1.symm
    · rfl
  right_inv p := by
    rcases p with ⟨⟨y, hy⟩, ⟨q, hfirst, hlast, hsteps⟩⟩
    change q 0 = y at hfirst
    subst y
    rfl

/-- An empty cut list has one endpoint sequence exactly when its endpoints agree. -/
theorem columnPieriSequence_card_nil {n : ℕ} (u w : Equiv.Perm (Fin n)) :
    Fintype.card (ColumnPieriSequence ([] : List (Fin (n - 1))) u w) =
      if u = w then 1 else 0 := by
  by_cases hw : u = w
  · subst w
    let : Unique (ColumnPieriSequence ([] : List (Fin (n - 1))) u u) :=
      { default := ⟨fun _ => u, rfl, rfl, fun j => Fin.elim0 j⟩
        uniq := fun q => by
          apply Subtype.ext
          funext i
          have hi : i = 0 := Fin.eq_zero i
          subst i
          exact q.property.1 }
    simp only [Fintype.card_unique, ite_true]
  · let : IsEmpty (ColumnPieriSequence ([] : List (Fin (n - 1))) u w) :=
      ⟨fun q => hw (q.property.1.symm.trans q.property.2.1)⟩
    rw [Fintype.card_of_isEmpty, ite_eq_right hw]

/-- Counting a nonempty column sequence sums the remaining counts over its first endpoints. -/
theorem columnPieriSequence_card_cons {n : ℕ} (cut : Fin (n - 1))
    (cuts : List (Fin (n - 1))) (u w : Equiv.Perm (Fin n)) :
    Fintype.card (ColumnPieriSequence (cut :: cuts) u w) =
      ∑ y : Equiv.Perm (Fin n), if ColumnPieriStep cut u y then
        Fintype.card (ColumnPieriSequence cuts y w) else 0 := by
  rw [Fintype.card_congr (columnPieriSequenceConsEquiv cut cuts u w), Fintype.card_sigma]
  simpa only [Finset.sum_filter] using
    (Finset.sum_subtype (p := ColumnPieriStep cut u)
      (Finset.univ.filter (ColumnPieriStep cut u))
      (fun y => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun y => Fintype.card (ColumnPieriSequence cuts y w))).symm

end Schubert.FinPermutation
