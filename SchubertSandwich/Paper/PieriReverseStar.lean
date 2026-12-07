import SchubertSandwich.Paper.PieriReverseBase
import SchubertSandwich.SchubertIntersections.TranspositionCyclesStar

/-! # Ordered star splits in the reverse tail

Read the last 2d factors backward. Each splits the current cycle at h; the
chosen positions therefore form a sublist of the marked cyclic order.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation Equiv.Perm

/-- Index the final 2d covers backward from the target. -/
def pieriReverseIndex {m : ℕ} (r : Fin (2 * (2 * m))) : Fin (3 * (2 * m)) :=
  ⟨3 * (2 * m) - 1 - r.val, by have := r.isLt; omega⟩

/-- The non-head endpoints chosen while reading the final covers backward. -/
def pieriReverseChoicesList {m : ℕ}
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m)) :
    List (Fin (pieriRank m)) :=
  List.ofFn (fun r : Fin (2 * (2 * m)) => (edges (pieriReverseIndex r)).1)

/-- Every backward-indexed final factor has the common right endpoint h. -/
theorem pieriReverse_edge_head {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) (r : Fin (2 * (2 * m))) :
    (edges (pieriReverseIndex r)).2 = pieriFinal a := by
  have hi : pieriReverseIndex r =
      (⟨2 * m + r.rev.val, by have := r.rev.isLt; omega⟩ : Fin (3 * (2 * m))) := by
    apply Fin.ext
    dsimp only [pieriReverseIndex]
    rw [Fin.val_rev]
    have := r.isLt
    omega
  rw [hi]
  exact pieriChain_tail_head a edges hend hcover htail r.rev

/-- The backward tail performs successive splits of the relative target cycle at h. -/
theorem pieriReverse_starSplits {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) :
    StarSplits (pieriFinal a) ((pieriInitial a)⁻¹ * pieriTarget a)
      (pieriReverseChoicesList edges) := by
  let choices := pieriReverseChoicesList edges
  have hlen : choices.length = 2 * (2 * m) := List.length_ofFn
  have hm : 3 * (2 * m) ≤ pieriRank m := by dsimp only [pieriRank]; omega
  have hne : ∀ i, (edges i).1 ≠ (edges i).2 := fun i => (hcover i).1.ne
  have hp := pieriChain_product a edges hend
  have hc : permutationCycleCount (transpositionProduct edges) =
      pieriRank m - 3 * (2 * m) := hp ▸ pieriRelative_cycleCount a
  have hdrop (k : ℕ) (hk : k ≤ 2 * (2 * m)) :
      StarSplits (pieriFinal a) (transpositionPrefix edges (3 * (2 * m) - k))
        (choices.drop k) := by
    apply Nat.decreasingInduction (n := 2 * (2 * m)) (m := k) (motive := fun k _ =>
      StarSplits (pieriFinal a) (transpositionPrefix edges (3 * (2 * m) - k))
        (choices.drop k)) ?_ ?_ hk
    · intro k hkm ih
      let r : Fin (2 * (2 * m)) := ⟨k, hkm⟩
      let j := pieriReverseIndex r
      have hh : (edges j).2 = pieriFinal a :=
        pieriReverse_edge_head a edges hend hcover htail r
      have hj : j.val + 1 = 3 * (2 * m) - k := by
        dsimp only [j, pieriReverseIndex, r]
        omega
      have hsplit := transpositionPrefix_sameCycle edges hne hm hc j
      rw [hh] at hsplit
      have hstate : transpositionPrefix edges (3 * (2 * m) - k) *
          Equiv.swap (pieriFinal a) (edges j).1 =
            transpositionPrefix edges (3 * (2 * m) - (k + 1)) := by
        calc
          _ = (transpositionPrefix edges j.val * Equiv.swap (edges j).1 (pieriFinal a)) *
                Equiv.swap (pieriFinal a) (edges j).1 := by
                  rw [← hj, transpositionPrefix_succ, hh]
          _ = transpositionPrefix edges j.val := by
            rw [Equiv.swap_comm (pieriFinal a), mul_assoc, Equiv.swap_mul_self, mul_one]
          _ = _ := congrArg (transpositionPrefix edges) (by
            dsimp only [j, pieriReverseIndex, r]
            omega)
      rw [List.drop_eq_getElem_cons (by omega : k < choices.length)]
      have hget : choices[k] = (edges j).1 := by
        simp only [choices, pieriReverseChoicesList, List.getElem_ofFn]
        rfl
      rw [hget]
      change (edges j).1 ≠ pieriFinal a ∧
        SameCycle (transpositionPrefix edges (3 * (2 * m) - k))
          (pieriFinal a) (edges j).1 ∧ _
      refine ⟨hh ▸ hne j, ?_, ?_⟩
      · exact (congrArg (fun t => SameCycle (transpositionPrefix edges t)
          (pieriFinal a) (edges j).1) hj).mp hsplit.symm
      · rwa [hstate]
    · rw [List.drop_eq_nil_iff.mpr (by omega : choices.length ≤ 2 * (2 * m))]
      trivial
  have h := hdrop 0 (by omega)
  simpa only [Nat.sub_zero, List.drop_zero, transpositionPrefix_final, hp] using h

/-- The chosen reverse positions occur in the original marked cyclic order. -/
theorem pieriReverse_choices_sublist {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) :
    (pieriReverseChoicesList edges).Sublist
      ((List.ofFn (pieriCycleTailEvent m)).map (pieriNumbering a)) := by
  have hs := pieriReverse_starSplits a edges hend hcover htail
  rw [pieriInitial_inv_target] at hs
  have hn := pieriPositionCycle_nodup a
  exact starSplits_sublist (pieriFinal a) _ (outside := 1) hn (fun _ _ => rfl)
    (by simpa only [one_mul, pieriPositionCycle, pieriCycleList, List.map_cons,
      pieriFinal] using hs)

end Sandwich
