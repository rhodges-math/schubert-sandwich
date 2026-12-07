import SchubertSandwich.Paper.PieriReverseMarkTypes
import Mathlib.Data.List.Sort

/-! # The forced final star word

Both the proposed chain and the prescribed continuation choose exactly B,G
from every job. Their target values strictly increase in reverse time, so the
two lists coincide. This determines every final transposition.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- The prescribed continuation crosses the appended cuts. -/
theorem pieriForward_tailCrosses {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) :
    pieriTailCrosses a (pieriForwardEdges a order) := by
  intro i
  refine ⟨pieriLastJob i, ?_⟩
  rw [pieriForwardEdges_last a order i]
  exact pieriLastEdges_cross_tail a i (pieriLastJob i)

/-- The reverse choices are precisely the B and G marks, once each. -/
theorem pieriReverse_choice_mem_iff {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) (p : Fin (pieriRank m)) :
    p ∈ pieriReverseChoicesList edges ↔
      ∃ job, p = pieriClosing a job ∨ p = pieriIntermediate a job := by
  have hclass (q : Fin (pieriRank m)) (hq : q ∈ pieriReverseChoicesList edges) :
      ∃ job, q = pieriClosing a job ∨ q = pieriIntermediate a job := by
    have hs := pieriReverse_choices_sublist a edges hend hcover htail
    obtain ⟨event, he, heq⟩ := List.mem_map.mp (hs.subset hq)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    let job := (finProdFinEquiv.symm i).1
    let tag := Equiv.swap (1 : Fin 3) 2 (finProdFinEquiv.symm i).2
    have heq' : pieriNumbering a (.inl (job, tag)) = q := heq
    have ht : tag = 0 ∨ tag = 1 ∨ tag = 2 := by omega
    rcases ht with ht | ht | ht
    · rw [ht] at heq'
      rw [← heq'] at hq
      exact False.elim (pieriReverse_excludes_A a edges hend hcover htail job hq)
    · rw [ht] at heq'
      exact ⟨job, Or.inr heq'.symm⟩
    · rw [ht] at heq'
      exact ⟨job, Or.inl heq'.symm⟩
  let marks (q : Fin (2 * m) × Bool) : Fin (pieriRank m) :=
    pieriNumbering a (.inl (q.1, if q.2 then 1 else 2))
  have hinj : Function.Injective marks := by
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    have h := Sum.inl.inj ((pieriNumbering a).injective he)
    have hj : i = j := congrArg Prod.fst h
    apply Prod.ext hj
    have ht := congrArg Prod.snd h
    cases b <;> cases c <;> simp_all
  let allowed := (Finset.univ : Finset (Fin (2 * m) × Bool)).image marks
  have hallowed (q : Fin (pieriRank m)) :
      q ∈ allowed ↔ ∃ job, q = pieriClosing a job ∨ q = pieriIntermediate a job := by
    constructor
    · intro hq
      obtain ⟨⟨job, b⟩, _, he⟩ := Finset.mem_image.mp hq
      cases b
      · exact ⟨job, Or.inl he.symm⟩
      · exact ⟨job, Or.inr he.symm⟩
    · rintro ⟨job, hq | hq⟩
      · exact Finset.mem_image.mpr ⟨(job, false), Finset.mem_univ _, hq.symm⟩
      · exact Finset.mem_image.mpr ⟨(job, true), Finset.mem_univ _, hq.symm⟩
  have hsub : (pieriReverseChoicesList edges).toFinset ⊆ allowed := by
    intro q hq
    exact (hallowed q).mpr (hclass q (List.mem_toFinset.mp hq))
  have hn : (pieriReverseChoicesList edges).Nodup :=
    List.nodup_ofFn.mpr (pieriReverse_points_injective a edges hend hcover htail)
  have hcard : (pieriReverseChoicesList edges).toFinset.card = allowed.card := by
    rw [List.toFinset_card_of_nodup hn, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    simp only [pieriReverseChoicesList, List.length_ofFn]
    omega
  rw [← List.mem_toFinset, Finset.eq_of_subset_of_card_le hsub hcard.ge]
  exact hallowed p

/-- The ordered reverse choices coincide with those of the prescribed forward word. -/
theorem pieriReverse_choices_eq {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) :
    pieriReverseChoicesList edges = pieriReverseChoicesList (pieriForwardEdges a 1) := by
  let R := fun p q : Fin (pieriRank m) => (pieriTarget a p).val < (pieriTarget a q).val
  let : Std.Antisymm R := ⟨fun _ _ hpq hqp => False.elim (lt_asymm hpq hqp)⟩
  let : Std.Irrefl R := ⟨fun _ => lt_irrefl _⟩
  have hfirst : (pieriReverseChoicesList edges).Pairwise R := by
    apply List.pairwise_ofFn.mpr
    exact fun r s hrs => pieriReverse_values_strictMono a edges hend hcover htail hrs
  have hlast : (pieriReverseChoicesList (pieriForwardEdges a 1)).Pairwise R := by
    apply List.pairwise_ofFn.mpr
    exact fun r s hrs => pieriReverse_values_strictMono a (pieriForwardEdges a 1)
      (pieriForward_endpoint a 1) (pieriForward_cover a 1) (pieriForward_tailCrosses a 1) hrs
  apply hfirst.eq_of_mem_iff hlast
  intro p
  rw [pieriReverse_choice_mem_iff a edges hend hcover htail,
    pieriReverse_choice_mem_iff a (pieriForwardEdges a 1) (pieriForward_endpoint a 1)
      (pieriForward_cover a 1) (pieriForward_tailCrosses a 1)]

/-- Every final transposition is the prescribed descending G,H or B,H swap. -/
theorem pieriReverse_tail_edges {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) (i : Fin (2 * (2 * m))) :
    edges ⟨2 * m + i.val, by have := i.isLt; omega⟩ = pieriLastEdges a i := by
  have hL := pieriReverse_choices_eq a edges hend hcover htail
  have hF := List.ofFn_injective hL
  have hp := congrFun hF i.rev
  have hi : pieriReverseIndex i.rev =
      (⟨2 * m + i.val, by have := i.isLt; omega⟩ : Fin (3 * (2 * m))) := by
    apply Fin.ext
    dsimp only [pieriReverseIndex]
    rw [Fin.val_rev]
    have := i.isLt
    omega
  rw [hi, pieriForwardEdges_last a 1 i] at hp
  apply Prod.ext hp
  exact pieriChain_tail_head a edges hend hcover htail i

/-- In reverse time the two chosen positions of each job are its closing and intermediate marks. -/
theorem pieriBackwardLastSwaps_spec {m : ℕ} (a : AllocationIntervals m)
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m))
    (hend : monkPathVertex (pieriInitial a) edges (3 * (2 * m)) = pieriTarget a)
    (hcover : ∀ i, UpwardSwap (monkPathVertex (pieriInitial a) edges i.val) (edges i))
    (htail : pieriTailCrosses a edges) (j : Fin (2 * m)) :
    edges (pieriReverseIndex ⟨2 * j.val, by have := j.isLt; omega⟩) =
      (pieriClosing a j, pieriFinal a) ∧
    edges (pieriReverseIndex ⟨2 * j.val + 1, by have := j.isLt; omega⟩) =
      (pieriIntermediate a j, pieriFinal a) := by
  have hrev := Fin.val_rev j
  have hbound := j.isLt
  have hbound' := j.rev.isLt
  have even : pieriReverseIndex ⟨2 * j.val, by omega⟩ =
      (⟨2 * m + (2 * j.rev.val + 1), by omega⟩ : Fin (3 * (2 * m))) := by
    apply Fin.ext
    simp only [pieriReverseIndex, Fin.val_rev]
    omega
  have odd : pieriReverseIndex ⟨2 * j.val + 1, by omega⟩ =
      (⟨2 * m + 2 * j.rev.val, by omega⟩ : Fin (3 * (2 * m))) := by
    apply Fin.ext
    simp only [pieriReverseIndex, Fin.val_rev]
    omega
  constructor
  · rw [even, pieriReverse_tail_edges a edges hend hcover htail
      ⟨2 * j.rev.val + 1, by omega⟩, pieriLastEdges_odd, Fin.rev_rev]
  · rw [odd, pieriReverse_tail_edges a edges hend hcover htail
      ⟨2 * j.rev.val, by omega⟩, pieriLastEdges_even, Fin.rev_rev]

end Sandwich
