import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsBase

/-! # The rank-two cut weights

Disjoint roots contribute their cut-indicator product. On three ordered positions,
the common-left and middle contributions cancel; common-right and middle contributions
sum to two exactly when the upper pair crosses the cut.
-/

namespace Schubert.FinPermutation

open scoped BigOperators

/-- The truncated root pairing is the difference of its two endpoint evaluations. -/
theorem twoCoverWeight_eq {n : ℕ} (cut : Fin (n - 1)) (e f : Fin n × Fin n) :
    twoCoverWeight cut e f = crossingEntry cut e * crossingEntry cut f -
      ((if e.1.val ≤ cut.val then rootEntry e.1 f else 0) -
        (if e.2.val ≤ cut.val then rootEntry e.2 f else 0)) := by
  unfold twoCoverWeight
  congr 1
  calc
    (∑ i : Fin n, if i.val ≤ cut.val then rootEntry i e * rootEntry i f else 0) =
        ∑ i : Fin n,
          ((if i = e.1 then (if i.val ≤ cut.val then rootEntry i f else 0) else 0) -
            (if i = e.2 then (if i.val ≤ cut.val then rootEntry i f else 0) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold rootEntry
      split_ifs <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Reversing the two factors preserves their cut weight. -/
theorem twoCoverWeight_comm {n : ℕ} (cut : Fin (n - 1)) (e f : Fin n × Fin n) :
    twoCoverWeight cut e f = twoCoverWeight cut f e := by
  simp only [twoCoverWeight, mul_comm]

/-- Disjoint roots have no signed-root pairing. -/
theorem twoCoverWeight_disjoint {n : ℕ} (cut : Fin (n - 1)) (e f : Fin n × Fin n)
    (h11 : e.1 ≠ f.1) (h12 : e.1 ≠ f.2) (h21 : e.2 ≠ f.1) (h22 : e.2 ≠ f.2) :
    twoCoverWeight cut e f = crossingEntry cut e * crossingEntry cut f := by
  rw [twoCoverWeight_eq]
  simp only [rootEntry, h11, h12, h21, h22, ite_false, sub_self, ite_self, sub_zero]

/-- The common-left root pair contributes minus the cut indicator at the middle position. -/
theorem twoCoverWeight_common_left {n : ℕ} (cut : Fin (n - 1)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) :
    twoCoverWeight cut (a, b) (a, c) = -(if b.val ≤ cut.val then 1 else 0) := by
  rw [twoCoverWeight_eq]
  have hac := lt_trans hab hbc
  simp only [rootEntry, crossingEntry, ite_true, hbc.ne, hac.ne, ite_false, sub_zero]
  split_ifs <;> omega

/-- Roots meeting at the middle position contribute its cut indicator. -/
theorem twoCoverWeight_middle {n : ℕ} (cut : Fin (n - 1)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) :
    twoCoverWeight cut (a, b) (b, c) = (if b.val ≤ cut.val then 1 else 0) := by
  rw [twoCoverWeight_eq]
  have hac := lt_trans hab hbc
  simp only [rootEntry, crossingEntry, hab.ne, hbc.ne, hac.ne, ite_true, ite_false, sub_zero]
  split_ifs <;> omega

/-- The common-right root pair changes sign when the cut passes its right endpoint. -/
theorem twoCoverWeight_common_right {n : ℕ} (cut : Fin (n - 1)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) :
    twoCoverWeight cut (a, c) (b, c) =
      (if b.val ≤ cut.val then 1 else 0) - 2 * (if c.val ≤ cut.val then 1 else 0) := by
  rw [twoCoverWeight_eq]
  have hac := lt_trans hab hbc
  simp only [rootEntry, crossingEntry, hab.ne, hac.ne, ite_true, ite_false, sub_zero]
  split_ifs <;> omega

/-- Common-left and middle two-step factorizations have cancelling weights. -/
theorem twoCoverWeight_left_cancel {n : ℕ} (cut : Fin (n - 1)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) :
    twoCoverWeight cut (a, b) (a, c) + twoCoverWeight cut (a, b) (b, c) = 0 := by
  rw [twoCoverWeight_common_left cut a b c hab hbc, twoCoverWeight_middle cut a b c hab hbc]
  exact neg_add_cancel _

/-- Common-right and middle factorizations count a column crossing with multiplicity two. -/
theorem twoCoverWeight_right_twice {n : ℕ} (cut : Fin (n - 1)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) :
    twoCoverWeight cut (a, c) (b, c) + twoCoverWeight cut (a, b) (b, c) =
      if b.val ≤ cut.val ∧ cut.val < c.val then 2 else 0 := by
  rw [twoCoverWeight_common_right cut a b c hab hbc, twoCoverWeight_middle cut a b c hab hbc]
  split_ifs <;> omega

end Schubert.FinPermutation
