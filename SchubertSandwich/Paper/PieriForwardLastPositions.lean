import SchubertSandwich.Paper.PieriForwardPositions

/-! # Distinct endpoints of the final star word

The G and B positions are all different and lie before the final position.
Both types of endpoints precede every appended tail cut.
-/

noncomputable section

namespace Sandwich

open Permanents

/-- The non-head endpoints of the final star word are pairwise different. -/
theorem pieriLastPoints_injective {m : ℕ} (a : AllocationIntervals m) :
    Function.Injective (fun i : Fin (2 * (2 * m)) => (pieriLastEdges a i).1) := by
  intro i j h
  have hiBound := i.isLt
  have hjBound := j.isLt
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
  · simp only [pieriLastEdges, hi, hj, ite_true] at h
    change pieriNumbering a (.inl (pieriLastJob i, 1)) =
      pieriNumbering a (.inl (pieriLastJob j, 1)) at h
    have hv := congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj ((pieriNumbering a).injective h)))
    dsimp only [pieriLastJob] at hv
    apply Fin.ext
    omega
  · simp only [pieriLastEdges, hi, hj, ite_true, ite_false] at h
    change pieriNumbering a (.inl (pieriLastJob i, 1)) =
      pieriNumbering a (.inl (pieriLastJob j, 2)) at h
    have ht := congrArg Prod.snd (Sum.inl.inj ((pieriNumbering a).injective h))
    norm_num at ht
  · simp only [pieriLastEdges, hi, hj, ite_true, ite_false] at h
    change pieriNumbering a (.inl (pieriLastJob i, 2)) =
      pieriNumbering a (.inl (pieriLastJob j, 1)) at h
    have ht := congrArg Prod.snd (Sum.inl.inj ((pieriNumbering a).injective h))
    norm_num at ht
  · simp only [pieriLastEdges, hi, hj, ite_false] at h
    change pieriNumbering a (.inl (pieriLastJob i, 2)) =
      pieriNumbering a (.inl (pieriLastJob j, 2)) at h
    have hv := congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj ((pieriNumbering a).injective h)))
    dsimp only [pieriLastJob] at hv
    apply Fin.ext
    omega

/-- Every transposition in the final word has increasing position endpoints. -/
theorem pieriLastEdges_ordered {m : ℕ} (a : AllocationIntervals m)
    (i : Fin (2 * (2 * m))) : (pieriLastEdges a i).1 < (pieriLastEdges a i).2 := by
  dsimp only [pieriLastEdges]
  split_ifs
  · exact pieriIntermediate_lt_final a _
  · exact pieriClosing_lt_final a _

/-- No non-head endpoint of the final word is the final position. -/
theorem pieriLastPoint_ne_final {m : ℕ} (a : AllocationIntervals m)
    (i : Fin (2 * (2 * m))) : (pieriLastEdges a i).1 ≠ pieriFinal a :=
  (pieriLastEdges_ordered a i).ne

/-- Every final star transposition crosses every appended tail cut. -/
theorem pieriLastEdges_cross_tail {m : ℕ} (a : AllocationIntervals m)
    (i : Fin (2 * (2 * m))) (cutJob : Fin (2 * m)) :
    (pieriLastEdges a i).1 ≤ pieriCutPosition a (.inr cutJob) ∧
      pieriCutPosition a (.inr cutJob) < (pieriLastEdges a i).2 := by
  have hp : (pieriLastEdges a i).1 < pieriCutPosition a (.inr cutJob) := by
    dsimp only [pieriLastEdges]
    split_ifs
    · exact pieriIntermediate_lt_tailCut a _ cutJob
    · exact lt_trans
        (pieriClosing_lt_intermediate a (pieriLastJob i) (pieriLastJob i))
        (pieriIntermediate_lt_tailCut a (pieriLastJob i) cutJob)
  exact ⟨hp.le, pieriTailCut_lt_final a cutJob⟩

end Sandwich
