import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-! # Indexed selection with the original stable list order -/

namespace RelativizedClasses

/-- The filter keeps the selected item at the count of passing items before it. -/
theorem getD_filter_prefixCount {A : Type*} (p : A → Bool) (l : List A)
    (i : ℕ) (hi : i < l.length) (pass : p l[i] = true) (default : A) :
    (l.filter p).getD ((l.take i).filter p).length default = l[i] := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a tail ih =>
    cases i with
    | zero =>
      have ha : p a = true := pass
      rw [List.take_zero, List.filter_nil, List.length_nil, List.filter_cons_of_pos ha,
        List.getD_cons_zero]
      rfl
    | succ i =>
      have htail : i < tail.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff]
        using hi
      have hp : p tail[i] = true := pass
      have h := ih i htail hp
      by_cases ha : p a
      · simp only [List.take_succ_cons, List.filter_cons_of_pos ha, List.length_cons,
        List.getD_cons_succ]
        exact h
      · simp only [List.take_succ_cons, List.filter_cons_of_neg ha]
        exact h

/-- Every valid output index has a passing source slot with exactly that many
earlier passing entries. -/
theorem exists_source_of_filterIndex {A : Type*} (p : A → Bool) (l : List A)
    (rank : ℕ) (hr : rank < (l.filter p).length) :
    ∃ (i : ℕ) (hi : i < l.length),
      p l[i] = true ∧ ((l.take i).filter p).length = rank := by
  induction l generalizing rank with
  | nil => exact False.elim (Nat.not_lt_zero _ hr)
  | cons a tail ih =>
    by_cases ha : p a
    · rw [List.filter_cons_of_pos ha, List.length_cons] at hr
      cases rank with
      | zero => exact ⟨0, by simp, ha, rfl⟩
      | succ rank =>
        obtain ⟨i, hi, hpass, he⟩ := ih rank (Nat.lt_of_succ_lt_succ hr)
        refine ⟨i + 1, by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi, hpass, ?_⟩
        rw [List.take_succ_cons, List.filter_cons_of_pos ha, List.length_cons, he]
    · rw [List.filter_cons_of_neg ha] at hr
      obtain ⟨i, hi, hpass, he⟩ := ih rank hr
      refine ⟨i + 1, by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi, hpass, ?_⟩
      rw [List.take_succ_cons, List.filter_cons_of_neg ha, he]

end RelativizedClasses
