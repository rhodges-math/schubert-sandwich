import SchubertSandwich.Paper.PieriReverseJobs

/-! # Rigidity of chains crossing the final cuts

The tail is forced. Each earlier factor is a job transposition, and minimal
cycle refinement forbids repeating a factor. There are d factors and d jobs,
so their order is a permutation and the whole word is the prescribed one.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- Every saturated chain with the required final crossings has the prescribed word. -/
theorem pieriReverse_word {m : ℕ} (a : AllocationIntervals m) (hm : 0 < m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hEnd : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hCover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (hCuts : pieriTailCrosses a edges) :
    ∃ order : Equiv.Perm (Fin (2 * m)), edges = pieriForwardEdges a order := by
  let jobAt : Fin (2 * m) → Fin (2 * m) := fun i =>
    Classical.choose (pieriReverse_first_edge a edges hEnd hCover hCuts i)
  have hjob (i : Fin (2 * m)) : edges ⟨i.val, by have := i.isLt; omega⟩ =
      (pieriOpening a (jobAt i), pieriClosing a (jobAt i)) :=
    Classical.choose_spec (pieriReverse_first_edge a edges hEnd hCover hCuts i)
  have hsize : 3 * (2 * m) ≤ pieriRank m := by dsimp only [pieriRank]; omega
  have hp := pieriChain_product a edges hEnd
  have hc : permutationCycleCount (transpositionProduct edges) =
      pieriRank m - 3 * (2 * m) := hp ▸ pieriRelative_cycleCount a
  have hne : ∀ i, (edges i).1 ≠ (edges i).2 := fun i => (hCover i).1.ne
  have hdistinct (i j : Fin (2 * m)) (hij : i.val < j.val) : jobAt i ≠ jobAt j := by
    intro heq
    let ii : Fin (3 * (2 * m)) := ⟨i.val, by have := i.isLt; omega⟩
    let jj : Fin (3 * (2 * m)) := ⟨j.val, by have := j.isLt; omega⟩
    have he : edges ii = edges jj := by rw [hjob i, hjob j, heq]
    have hs := transpositionPrefix_sameCycle edges hne hsize hc ii
    rw [he] at hs
    have hs' := transpositionPrefix_refines edges hne hsize hc
      (by dsimp only [ii, jj]; omega : ii.val + 1 ≤ jj.val) jj.isLt.le hs
    exact transpositionPrefix_joins edges hne hsize hc jj hs'
  have hinj : Function.Injective jobAt := by
    intro i j heq
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact hdistinct i j hlt heq
    · exact hdistinct j i hgt heq.symm
  let order : Equiv.Perm (Fin (2 * m)) :=
    Equiv.ofBijective jobAt ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨order, ?_⟩
  funext i
  by_cases hi : i.val < 2 * m
  · let j : Fin (2 * m) := ⟨i.val, hi⟩
    have hf := pieriForwardEdges_first a order j
    have he := hjob j
    exact he.trans hf.symm
  · let j : Fin (2 * (2 * m)) := ⟨i.val - 2 * m, by have := i.isLt; omega⟩
    have hidx : (⟨2 * m + j.val, by have := j.isLt; omega⟩ : Fin (3 * (2 * m))) = i := by
      apply Fin.ext
      dsimp only [j]
      omega
    have hf := pieriForwardEdges_last a order j
    have he := pieriReverse_tail_edges a edges hEnd hCover hCuts j
    rw [hidx] at hf he
    exact he.trans hf.symm

end Sandwich
