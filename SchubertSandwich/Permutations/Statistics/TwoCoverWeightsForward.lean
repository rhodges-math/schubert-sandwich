import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsSums

/-! # The weighted identity for a forward three-cycle

Thinness reduces a nonempty interval to the common-left or common-right case. If
the middle path is absent, every candidate path and every column step are absent.
-/

namespace Schubert.FinPermutation

open Equiv Equiv.Perm
open scoped BigOperators

/-- The rank-two weighted identity holds for either increasing path of a forward three-cycle. -/
theorem twoCover_sum_forward {n : ℕ} (cut : Fin (n - 1)) (u : Perm (Fin n))
    (a b c : Fin n) (hab : a < b) (hbc : b < c) :
    (∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
      if TwoCoverPath u ((u * swap a b) * swap b c) e f then twoCoverWeight cut e f else 0) =
      if ColumnPieriStep cut u ((u * swap a b) * swap b c) then 2 else 0 := by
  classical
  by_cases hmid : UpwardSwap u (a, b) ∧ UpwardSwap (u * swap a b) (b, c)
  · rcases (upward_diamond_iff u a b c hab hbc).mp hmid with hleft | hright
    · rw [twoCover_sum_left cut u a b c hab hbc hmid hleft,
        ite_eq_right (columnPieriStep_not_left cut u a b c hab hbc hleft)]
    · rw [twoCover_sum_right cut u a b c hab hbc hmid hright]
      simp only [columnPieriStep_right_iff cut u a b c hab hbc hright]
  · have hall (e f : Fin n × Fin n) :
        ¬TwoCoverPath u ((u * swap a b) * swap b c) e f := by
      intro hp
      have hprod : swap e.1 e.2 * swap f.1 f.2 = swap a b * swap b c := by
        apply mul_left_cancel (a := u)
        simpa only [mul_assoc] using hp.2.2.symm
      rcases twoSwap_triple_factors a b c e f hab hbc hp.1.1 hp.2.1.1 hprod with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmid ⟨hp.1, hp.2.1⟩
      · exact hmid (upward_middle_of_left u a b c hab hbc hp.1 hp.2.1)
      · exact hmid (upward_middle_of_right u a b c hab hbc hp.1 hp.2.1)
    have hnop : ¬ColumnPieriStep cut u ((u * swap a b) * swap b c) := by
      intro hp
      obtain ⟨e, f, hpath, _, _, _⟩ :=
        (columnPieriStep_iff_path cut u ((u * swap a b) * swap b c)).mp hp
      exact hall e f hpath
    simp only [hall, ite_false, Finset.sum_const_zero, hnop]

end Schubert.FinPermutation
