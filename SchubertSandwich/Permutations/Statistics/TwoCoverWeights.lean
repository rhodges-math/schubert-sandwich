import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsDisjoint
import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsReflections

/-! # The rank-two weighted column identity

Every nonempty two-cover interval has either disjoint roots or one of the two
three-cycle endpoints. The corresponding path classification and cut weights give
twice the two-box column indicator. Empty intervals contribute zero on both sides.
-/

namespace Schubert.FinPermutation

open Equiv Equiv.Perm
open scoped BigOperators

/-- The cut-square minus signed-root-square coefficient counts each column step twice. -/
theorem twoCoverWeight_sum {n : ℕ} (cut : Fin (n - 1)) (u w : Perm (Fin n)) :
    (∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
      if UpwardSwap u e ∧ UpwardSwap (u * swap e.1 e.2) f ∧
          w = (u * swap e.1 e.2) * swap f.1 f.2
        then twoCoverWeight cut e f else 0) =
      if ColumnPieriStep cut u w then (2 : ℤ) else 0 := by
  classical
  change (∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
      if TwoCoverPath u w e f then twoCoverWeight cut e f else 0) =
    if ColumnPieriStep cut u w then 2 else 0
  by_cases hex : ∃ e f : Fin n × Fin n, TwoCoverPath u w e f
  · obtain ⟨⟨p, q⟩, ⟨r, s⟩, hp⟩ := hex
    have he : p < q := hp.1.1
    have hf : r < s := hp.2.1.1
    have hne : (p, q) ≠ (r, s) := hp.1.ne_next hp.2.1
    have hw : w = (u * swap p q) * swap r s := hp.2.2
    by_cases hpr : p = r
    · subst r
      have hqs : q ≠ s := fun h => hne (Prod.ext rfl h)
      rcases lt_or_gt_of_ne hqs with hqs | hsq
      · have hcan : (u * swap p q) * swap p s = (u * swap q s) * swap p q :=
          (twoSwap_reverse_left u p q s he hqs).symm
        simpa only [hw, hcan] using twoCover_sum_backward cut u p q s he hqs
      · have hcan : (u * swap p q) * swap p s = (u * swap p s) * swap s q := by
          simpa only [mul_assoc] using congrArg (fun T : Perm (Fin n) => u * T)
            (twoSwap_triple_left_eq p s q hf hsq).symm
        simpa only [hw, hcan] using twoCover_sum_forward cut u p s q hf hsq
    by_cases hps : p = s
    · subst s
      simpa only [hw] using twoCover_sum_backward cut u r p q hf he
    by_cases hqr : q = r
    · subst r
      simpa only [hw] using twoCover_sum_forward cut u p q s he hf
    by_cases hqs : q = s
    · subst s
      rcases lt_or_gt_of_ne hpr with hpr | hrp
      · have hcan : (u * swap p q) * swap r q = (u * swap r q) * swap p r :=
          (twoSwap_reverse_right u p r q hpr hf).symm
        simpa only [hw, hcan] using twoCover_sum_backward cut u p r q hpr hf
      · have hcan : (u * swap p q) * swap r q = (u * swap r p) * swap p q := by
          simpa only [mul_assoc] using congrArg (fun T : Perm (Fin n) => u * T)
            (twoSwap_triple_right_eq r p q hrp he).symm
        simpa only [hw, hcan] using twoCover_sum_forward cut u r p q hrp he
    · simpa only [hw] using
        twoCover_sum_disjoint cut u (p, q) (r, s) hp.1 hp.2.1 hpr hps hqr hqs
  · have hall (e f : Fin n × Fin n) : ¬TwoCoverPath u w e f :=
      fun h => hex ⟨e, f, h⟩
    have hnop : ¬ColumnPieriStep cut u w := by
      intro h
      obtain ⟨e, f, hp, _, _, _⟩ := (columnPieriStep_iff_path cut u w).mp h
      exact hall e f hp
    simp only [hall, ite_false, Finset.sum_const_zero, hnop]

end Schubert.FinPermutation
