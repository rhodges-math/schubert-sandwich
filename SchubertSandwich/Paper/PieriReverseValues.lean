import SchubertSandwich.Paper.PieriReverseStar

/-! # Increasing target values along reverse star choices

A chosen position is never touched again in the forward tail, so its target
value is the head value immediately before its forward swap. Upward star covers
strictly decrease the head value in forward time, hence the chosen target values
strictly increase in reverse time.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- The reverse tail chooses pairwise distinct positions. -/
theorem pieriReverse_points_injective {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) :
    Function.Injective (fun r : Fin (2 * (2 * m)) => (edges (pieriReverseIndex r)).1) := by
  have hn := pieriPositionCycle_nodup a
  change (pieriFinal a ::
    (List.ofFn (pieriCycleTailEvent m)).map (pieriNumbering a)).Nodup at hn
  have hs := pieriReverse_choices_sublist a edges hend hcover htail
  exact List.nodup_ofFn.mp ((List.nodup_cons.mp hn).2.sublist hs)

/-- A reverse choice has in the target the head value just before its forward swap. -/
theorem pieriReverse_target_choice {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) (r : Fin (2 * (2 * m))) :
    pieriTarget a (edges (pieriReverseIndex r)).1 =
      monkPathVertex (pieriInitial a) edges (pieriReverseIndex r).val (pieriFinal a) := by
  let j := pieriReverseIndex r
  let p := (edges j).1
  have hh : (edges j).2 = pieriFinal a :=
    pieriReverse_edge_head a edges hend hcover htail r
  have hphead : p ≠ pieriFinal a := by
    exact hh ▸ (hcover j).1.ne
  have hinj := pieriReverse_points_injective a edges hend hcover htail
  have hstable (k : ℕ) (hl : j.val + 1 ≤ k) (hk : k ≤ 3 * (2 * m)) :
      monkPathVertex (pieriInitial a) edges k p =
        monkPathVertex (pieriInitial a) edges (j.val + 1) p := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases he : k + 1 = j.val + 1
      · rw [he]
      have hjk : j.val < k := by omega
      have hkm : k < 3 * (2 * m) := by omega
      let s : Fin (2 * (2 * m)) := ⟨3 * (2 * m) - 1 - k, by
        have := r.isLt
        dsimp only [j, pieriReverseIndex] at hjk
        omega⟩
      have hs : pieriReverseIndex s = (⟨k, hkm⟩ : Fin (3 * (2 * m))) := by
        apply Fin.ext
        dsimp only [pieriReverseIndex, s]
        omega
      have hleft : p ≠ (edges ⟨k, hkm⟩).1 := by
        intro heq
        have heq' : (edges (pieriReverseIndex r)).1 =
            (edges (pieriReverseIndex s)).1 := by simpa only [hs, p, j] using heq
        have hidx := congrArg (fun t => (pieriReverseIndex t).val) (hinj heq')
        rw [hs] at hidx
        change j.val = k at hidx
        omega
      have hright : p ≠ (edges ⟨k, hkm⟩).2 := by
        have hh' := pieriReverse_edge_head a edges hend hcover htail s
        rw [hs] at hh'
        exact hh'.symm ▸ hphead
      rw [monkPathVertex_succ _ _ ⟨k, hkm⟩]
      change monkPathVertex (pieriInitial a) edges k
        (Equiv.swap (edges ⟨k, hkm⟩).1 (edges ⟨k, hkm⟩).2 p) = _
      rw [Equiv.swap_apply_of_ne_of_ne hleft hright]
      exact ih (by omega) (by omega)
  have hv := hstable (3 * (2 * m)) (Nat.succ_le_of_lt j.isLt) le_rfl
  rw [hend] at hv
  have hstep := monkPathVertex_succ (pieriInitial a) edges j
  have hpoint : monkPathVertex (pieriInitial a) edges (j.val + 1) p =
      monkPathVertex (pieriInitial a) edges j.val (pieriFinal a) := by
    rw [hstep]
    change monkPathVertex (pieriInitial a) edges j.val (Equiv.swap p (edges j).2 p) = _
    rw [Equiv.swap_apply_left, hh]
  exact hv.trans hpoint

/-- The head value strictly decreases along every nonempty forward tail interval. -/
theorem pieriChain_head_decreases {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) (j k : ℕ) (hj : 2 * m ≤ j) (hjk : j < k)
    (hk : k ≤ 3 * (2 * m)) :
    monkPathVertex (pieriInitial a) edges k (pieriFinal a) <
      monkPathVertex (pieriInitial a) edges j (pieriFinal a) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hkm : k < 3 * (2 * m) := by omega
    have hjk' : j ≤ k := by omega
    let r : Fin (2 * (2 * m)) := ⟨3 * (2 * m) - 1 - k, by omega⟩
    have hr : pieriReverseIndex r = (⟨k, hkm⟩ : Fin (3 * (2 * m))) := by
      apply Fin.ext
      dsimp only [pieriReverseIndex, r]
      omega
    have hh := pieriReverse_edge_head a edges hend hcover htail r
    rw [hr] at hh
    have hval := (hcover ⟨k, hkm⟩).value_lt
    rw [hh] at hval
    have hstep : monkPathVertex (pieriInitial a) edges (k + 1) (pieriFinal a) <
        monkPathVertex (pieriInitial a) edges k (pieriFinal a) := by
      rw [monkPathVertex_succ _ _ ⟨k, hkm⟩]
      change monkPathVertex (pieriInitial a) edges k
        (Equiv.swap (edges ⟨k, hkm⟩).1 (edges ⟨k, hkm⟩).2 (pieriFinal a)) < _
      rw [← hh, Equiv.swap_apply_right]
      simpa only [hh] using hval
    rcases hjk'.eq_or_lt with heq | hlt
    · simpa only [heq] using hstep
    · exact lt_trans hstep (ih hlt (by omega))

/-- Target values of the reverse choices are strictly increasing. -/
theorem pieriReverse_values_strictMono {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) :
    StrictMono (fun r : Fin (2 * (2 * m)) =>
      pieriTarget a (edges (pieriReverseIndex r)).1) := by
  intro r s hrs
  change pieriTarget a (edges (pieriReverseIndex r)).1 <
    pieriTarget a (edges (pieriReverseIndex s)).1
  rw [pieriReverse_target_choice a edges hend hcover htail r,
    pieriReverse_target_choice a edges hend hcover htail s]
  apply pieriChain_head_decreases a edges hend hcover htail
  · dsimp only [pieriReverseIndex]
    have := s.isLt
    omega
  · dsimp only [pieriReverseIndex]
    have := s.isLt
    change r.val < s.val at hrs
    omega
  · exact (pieriReverseIndex r).isLt.le

end Sandwich
