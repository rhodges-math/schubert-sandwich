import SchubertSandwich.Paper.ConditionalTargetDecoding

/-! # The first two scores and the distinct slopes -/

noncomputable section

namespace Sandwich

private def scoreKey {d : ℕ} (m : Fin d → ℕ) (s : ℕ) (i : Fin d) : ℕ :=
  d * targetScore m s i + i.val

private theorem scoreLe_of_keyLe {d : ℕ} {m : Fin d → ℕ} {s : ℕ} {i j : Fin d}
    (h : scoreKey m s i ≤ scoreKey m s j) : targetScore m s i ≤ targetScore m s j := by
  by_contra hn
  have hj : scoreKey m s j < d * (targetScore m s j + 1) := by
    rw [scoreKey, Nat.mul_add, Nat.mul_one]
    exact Nat.add_lt_add_left j.isLt _
  have hi : d * (targetScore m s j + 1) ≤ d * targetScore m s i :=
    Nat.mul_le_mul_left d (Nat.succ_le_of_lt (lt_of_not_ge hn))
  have ht := hj.trans_le (hi.trans (Nat.le_add_right _ i.val))
  exact (not_lt_of_ge h) ht

private theorem targetScoreOrder_perm {d : ℕ} (m : Fin d → ℕ) (s : ℕ) :
    (targetScoreOrder m s).Perm (List.finRange d) :=
  List.mergeSort_perm ..

private theorem targetScoreOrder_sorted {d : ℕ} (m : Fin d → ℕ) (s : ℕ) :
    (targetScoreOrder m s).Pairwise (fun i j => scoreKey m s i ≤ scoreKey m s j) := by
  unfold targetScoreOrder
  exact (List.pairwise_mergeSort
    (le := fun i j => decide (scoreKey m s i ≤ scoreKey m s j))
    (by intro i j k hij hjk; simpa only [decide_eq_true_eq] using
      (le_trans (of_decide_eq_true hij) (of_decide_eq_true hjk)))
    (by intro i j; simpa only [decide_eq_true_eq, Bool.or_eq_true] using
      le_total (scoreKey m s i) (scoreKey m s j)) _).imp fun h => of_decide_eq_true h

/-- The pivot and its first competitor attain the two smallest scores. -/
theorem firstTwoTargetScores {d : ℕ} (hd : 2 ≤ d) (m : Fin d → ℕ) (s : ℕ) :
    ∃ j i : Fin d, ∃ rest : List (Fin d),
      targetScoreOrder m s = j :: i :: rest ∧ j ≠ i ∧
      (∀ k, targetScore m s j ≤ targetScore m s k) ∧
      (∀ k, targetScore m s k = targetScore m s j → j ≤ k) ∧
      targetScore m s i = targetScore m s j + targetScoreGap m s ∧
      (∀ k ≠ j, targetScore m s j + targetScoreGap m s ≤ targetScore m s k) := by
  have hp := targetScoreOrder_perm m s
  have hlen : (targetScoreOrder m s).length = d := hp.length_eq.trans List.length_finRange
  cases he : targetScoreOrder m s with
  | nil => simp [he] at hlen; omega
  | cons j tail =>
    cases tail with
    | nil => simp [he] at hlen; omega
    | cons i rest =>
      have hpair := targetScoreOrder_sorted m s
      rw [he] at hpair
      obtain ⟨hj, hi⟩ := List.pairwise_cons.mp hpair
      obtain ⟨himin, _⟩ := List.pairwise_cons.mp hi
      have hdj : j ≠ i := by
        have hnd : (targetScoreOrder m s).Nodup := hp.nodup_iff.mpr (List.nodup_finRange _)
        rw [he] at hnd
        exact fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
      have hmem (k : Fin d) : k ∈ j :: i :: rest :=
        he ▸ hp.mem_iff.mpr (List.mem_finRange _)
      have hjmin (k : Fin d) : scoreKey m s j ≤ scoreKey m s k := by
        rcases List.mem_cons.mp (hmem k) with rfl | hk
        · exact le_rfl
        · exact hj _ hk
      have hkeyji : targetScore m s j ≤ targetScore m s i :=
        scoreLe_of_keyLe (hjmin i)
      have hgap : targetScore m s i = targetScore m s j + targetScoreGap m s := by
        unfold targetScoreGap
        rw [he]
        exact (Nat.add_sub_of_le hkeyji).symm
      refine ⟨j, i, rest, rfl, hdj, fun k => scoreLe_of_keyLe (hjmin k), ?_, hgap, ?_⟩
      · intro k hk
        have hh := hjmin k
        unfold scoreKey at hh
        rwa [hk, Nat.add_le_add_iff_left] at hh
      · intro k hk
        rw [← hgap]
        have hm : k ∈ i :: rest := (List.mem_cons.mp (hmem k)).resolve_left hk
        rcases List.mem_cons.mp hm with rfl | hm
        · exact le_rfl
        · exact scoreLe_of_keyLe (himin _ hm)

end Sandwich
