import SchubertSandwich.Paper.PieriReverseValues
import SchubertSandwich.Paper.PieriCycleTarget

/-! # The left endpoints of the forced reverse swaps

An opening position cannot be exchanged with the final position. Its
closing position would retain an intermediate value inside the swap.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation
open scoped Classical

private def cycleMarkOrder {m : ℕ} (a : AllocationIntervals m) (p : Fin (pieriRank m)) : ℕ :=
  match (pieriNumbering a).symm p with
  | .inl (job, tag) => 3 * job.val + (Equiv.swap (1 : Fin 3) 2 tag).val
  | .inr _ => 0

private theorem cycleMarkOrder_tail {m : ℕ} (a : AllocationIntervals m)
    (i : Fin ((2 * m) * 3)) : cycleMarkOrder a (pieriNumbering a (pieriCycleTailEvent m i)) =
      i.val := by
  let ij : Fin (2 * m) × Fin 3 := finProdFinEquiv.symm i
  simp only [cycleMarkOrder, Equiv.symm_apply_apply]
  change 3 * ij.1.val + (Equiv.swap (1 : Fin 3) 2 (Equiv.swap (1 : Fin 3) 2 ij.2)).val = i.val
  rw [Equiv.swap_apply_self]
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  change ij.2.val + 3 * ij.1.val = i.val at h
  omega

private theorem cycleMarkOrder_opening {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    cycleMarkOrder a (pieriOpening a job) = 3 * job.val := by
  simp only [cycleMarkOrder, pieriOpening, Equiv.symm_apply_apply,
    Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2), Fin.val_zero, Nat.add_zero]

private theorem cycleMarkOrder_closing {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    cycleMarkOrder a (pieriClosing a job) = 3 * job.val + 1 := by
  simp only [cycleMarkOrder, pieriClosing, Equiv.symm_apply_apply, Equiv.swap_apply_right]
  rfl

private theorem reverse_vertex_untouched {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) (r : Fin (2 * (2 * m))) (p : Fin (pieriRank m))
    (hh : p ≠ pieriFinal a)
    (hbefore : ∀ s : Fin (2 * (2 * m)), s < r → p ≠ (edges (pieriReverseIndex s)).1) :
    monkPathVertex (pieriInitial a) edges ((pieriReverseIndex r).val + 1) p =
      pieriTarget a p := by
  let j := pieriReverseIndex r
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
      have hsr : s < r := by
        change s.val < r.val
        dsimp only [s]
        dsimp only [j, pieriReverseIndex] at hjk
        have := r.isLt
        omega
      have hleft := hbefore s hsr
      rw [hs] at hleft
      have hright := pieriReverse_edge_head a edges hend hcover htail s
      rw [hs] at hright
      rw [monkPathVertex_succ _ _ ⟨k, hkm⟩, Equiv.Perm.mul_apply, hright,
        Equiv.swap_apply_of_ne_of_ne hleft hh]
      exact ih (by omega) (by omega)
  rw [← hstable (3 * (2 * m)) (Nat.succ_le_of_lt j.isLt) le_rfl, hend]

private theorem reverse_order {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) :
    StrictMono (fun r : Fin (2 * (2 * m)) =>
      cycleMarkOrder a (edges (pieriReverseIndex r)).1) := by
  have ht : ((List.ofFn (pieriCycleTailEvent m)).map (pieriNumbering a)).Pairwise
      (fun x y => cycleMarkOrder a x < cycleMarkOrder a y) := by
    rw [List.map_ofFn, List.pairwise_ofFn]
    intro i j h
    simpa only [Function.comp_def, cycleMarkOrder_tail] using (show i.val < j.val from h)
  have h := ht.sublist (pieriReverse_choices_sublist a edges hend hcover htail)
  rw [pieriReverseChoicesList, List.pairwise_ofFn] at h
  exact h

/-- The closing mark blocks a downward swap of its own opening mark with the final position. -/
theorem pieriReverse_excludes_A {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) (job : Fin (2 * m)) :
    pieriOpening a job ∉ pieriReverseChoicesList edges := by
  intro hA
  obtain ⟨r, hleft⟩ := List.mem_ofFn.mp hA
  let i := pieriReverseIndex r
  have hright := pieriReverse_edge_head a edges hend hcover htail r
  have hAB := pieriOpening_lt_closing a job
  have hBhead := pieriClosing_lt_final a job
  have hnotB (s : Fin (2 * (2 * m))) (hs : s < r) :
      pieriClosing a job ≠ (edges (pieriReverseIndex s)).1 := by
    intro hB
    have h := reverse_order a edges hend hcover htail hs
    change cycleMarkOrder a (edges (pieriReverseIndex s)).1 <
      cycleMarkOrder a (edges (pieriReverseIndex r)).1 at h
    rw [← hB, hleft, cycleMarkOrder_closing, cycleMarkOrder_opening] at h
    omega
  have hb := reverse_vertex_untouched a edges hend hcover htail r (pieriClosing a job)
    hBhead.ne hnotB
  have ha : (monkPathVertex (pieriInitial a) edges i.val (pieriFinal a)).val =
      (pieriTarget a (pieriOpening a job)).val := by
    change (monkPathVertex (pieriInitial a) edges (pieriReverseIndex r).val
      (pieriFinal a)).val = _
    rw [← pieriReverse_target_choice a edges hend hcover htail r, hleft]
  rw [pieriTarget_opening] at ha
  rw [monkPathVertex_succ _ _ i, Equiv.Perm.mul_apply, hleft, hright,
    Equiv.swap_apply_of_ne_of_ne hAB.ne.symm hBhead.ne] at hb
  have hb' : (monkPathVertex (pieriInitial a) edges i.val (pieriClosing a job)).val =
    (pieriTarget a (pieriClosing a job)).val := congrArg Fin.val hb
  rw [pieriTarget_closing] at hb'
  have h := (upwardSwap_iff_gap _ _).mp (hcover i)
  rw [hleft, hright] at h
  have huv := h.2.1
  have hinj : (monkPathVertex (pieriInitial a) edges i.val (pieriOpening a job)).val ≠
      (monkPathVertex (pieriInitial a) edges i.val (pieriClosing a job)).val :=
    fun he => hAB.ne ((monkPathVertex (pieriInitial a) edges i.val).injective (Fin.ext he))
  exact h.2.2 _ hAB hBhead ⟨by omega, by omega⟩

end Sandwich
