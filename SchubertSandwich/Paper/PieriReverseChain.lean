import SchubertSandwich.Paper.PieriForwardLength

/-! # Saturated chains refining two-box endpoint sequences

Choose the two covers witnessing each column step and read the resulting word
in consecutive pairs. Its even vertices are the given endpoint sequence.
The final pairs cross the appended cuts of the construction.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

private abbrev PieriSequence {m : ℕ} (a : AllocationIntervals m) :=
  ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a)

private theorem cuts_length {m : ℕ} (a : AllocationIntervals m) :
    (pieriCuts a).length = m + 2 * m := by
  simp only [pieriCuts, List.length_ofFn]

private def chosenStep {m : ℕ} (a : AllocationIntervals m) (sequence : PieriSequence a)
    (j : Fin (pieriCuts a).length) :
    (Fin (pieriRank m) × Fin (pieriRank m)) × (Fin (pieriRank m) × Fin (pieriRank m)) :=
  let h := sequence.property.2.2 j
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private theorem chosenStep_spec {m : ℕ} (a : AllocationIntervals m)
    (sequence : PieriSequence a) (j : Fin (pieriCuts a).length) :
    MonkStep ((pieriCuts a).get j) (sequence.val j.castSucc) (chosenStep a sequence j).1 ∧
    MonkStep ((pieriCuts a).get j)
      (sequence.val j.castSucc * Equiv.swap (chosenStep a sequence j).1.1
        (chosenStep a sequence j).1.2) (chosenStep a sequence j).2 ∧
    (chosenStep a sequence j).1.1 ≠ (chosenStep a sequence j).2.1 ∧
    sequence.val j.succ = (sequence.val j.castSucc *
      Equiv.swap (chosenStep a sequence j).1.1 (chosenStep a sequence j).1.2) *
      Equiv.swap (chosenStep a sequence j).2.1 (chosenStep a sequence j).2.2 :=
  Classical.choose_spec (Classical.choose_spec (sequence.property.2.2 j))

/-- Refine each column endpoint by its chosen pair of witnessing covers. -/
def pieriSequenceEdges {m : ℕ} (a : AllocationIntervals m)
    (sequence : ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a))
    (i : Fin (3 * (2 * m))) : Fin (pieriRank m) × Fin (pieriRank m) :=
  let j : Fin (pieriCuts a).length := ⟨i.val / 2, by
    have hlen := cuts_length a
    have := i.isLt
    omega⟩
  if i.val % 2 = 0 then (chosenStep a sequence j).1 else (chosenStep a sequence j).2

private theorem sequenceEdges_even {m : ℕ} (a : AllocationIntervals m)
    (sequence : PieriSequence a) (j : Fin (pieriCuts a).length) :
    pieriSequenceEdges a sequence ⟨2 * j.val, by
      have hlen := cuts_length a; have := j.isLt; omega⟩ = (chosenStep a sequence j).1 := by
  have hi : (⟨(2 * j.val) / 2, by have := j.isLt; omega⟩ :
      Fin (pieriCuts a).length) = j := by
    apply Fin.ext
    change (2 * j.val) / 2 = j.val
    omega
  simp only [pieriSequenceEdges, show 2 * j.val % 2 = 0 by omega, ite_true, hi]

private theorem sequenceEdges_odd {m : ℕ} (a : AllocationIntervals m)
    (sequence : PieriSequence a) (j : Fin (pieriCuts a).length) :
    pieriSequenceEdges a sequence ⟨2 * j.val + 1, by
      have hlen := cuts_length a; have := j.isLt; omega⟩ = (chosenStep a sequence j).2 := by
  have hi : (⟨(2 * j.val + 1) / 2, by have := j.isLt; omega⟩ :
      Fin (pieriCuts a).length) = j := by
    apply Fin.ext
    change (2 * j.val + 1) / 2 = j.val
    omega
  simp only [pieriSequenceEdges, show ¬(2 * j.val + 1) % 2 = 0 by omega, ite_false, hi]

/-- The even vertices of the chosen cover word are the original column endpoints. -/
theorem pieriSequenceEdges_vertex {m : ℕ} (a : AllocationIntervals m)
    (sequence : ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a))
    (k : ℕ) (hk : k ≤ (pieriCuts a).length) :
    monkPathVertex (pieriInitial a) (pieriSequenceEdges a sequence) (2 * k) =
      sequence.val ⟨k, by omega⟩ := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, monkPathVertex_zero]
    apply Eq.trans sequence.property.1.symm
    apply congrArg sequence.val
    apply Fin.ext
    rfl
  | succ k ih =>
    have hk' : k < (pieriCuts a).length := by omega
    let j : Fin (pieriCuts a).length := ⟨k, hk'⟩
    have hlen := cuts_length a
    have hj : k < m + 2 * m := by omega
    have hfirst := monkPathVertex_succ (pieriInitial a) (pieriSequenceEdges a sequence)
      ⟨2 * k, by omega⟩
    have hsecond := monkPathVertex_succ (pieriInitial a) (pieriSequenceEdges a sequence)
      ⟨2 * k + 1, by omega⟩
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, hsecond, hfirst, ih (by omega)]
    rw [sequenceEdges_even a sequence j, sequenceEdges_odd a sequence j]
    exact (chosenStep_spec a sequence j).2.2.2.symm

private theorem sequence_vertex_odd {m : ℕ} (a : AllocationIntervals m)
    (sequence : PieriSequence a) (j : Fin (pieriCuts a).length) :
    monkPathVertex (pieriInitial a) (pieriSequenceEdges a sequence) (2 * j.val + 1) =
      sequence.val j.castSucc * Equiv.swap (chosenStep a sequence j).1.1
        (chosenStep a sequence j).1.2 := by
  have hlen := cuts_length a
  have hj := j.isLt
  rw [monkPathVertex_succ _ _ ⟨2 * j.val, by omega⟩,
    sequenceEdges_even a sequence j, pieriSequenceEdges_vertex a sequence _ j.isLt.le]
  apply congrArg (fun P => P * Equiv.swap (chosenStep a sequence j).1.1
    (chosenStep a sequence j).1.2)
  apply congrArg sequence.val
  apply Fin.ext
  rfl

/-- Each chosen cover crosses the cut of the column step it refines. -/
theorem pieriSequenceEdges_monkStep {m : ℕ} (a : AllocationIntervals m)
    (sequence : ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a))
    (i : Fin (3 * (2 * m))) :
    let j : Fin (pieriCuts a).length := ⟨i.val / 2, by
      have hlen := cuts_length a; have := i.isLt; omega⟩
    MonkStep ((pieriCuts a).get j)
      (monkPathVertex (pieriInitial a) (pieriSequenceEdges a sequence) i.val)
      (pieriSequenceEdges a sequence i) := by
  let j : Fin (pieriCuts a).length := ⟨i.val / 2, by
    have hlen := cuts_length a; have := i.isLt; omega⟩
  change MonkStep ((pieriCuts a).get j) _ _
  have hlen := cuts_length a
  have hj := j.isLt
  by_cases hp : i.val % 2 = 0
  · have hi : i.val = 2 * j.val := by dsimp only [j]; omega
    have hv := congrArg (fun k : ℕ =>
      monkPathVertex (pieriInitial a) (pieriSequenceEdges a sequence) k) hi
    have he : pieriSequenceEdges a sequence i = (chosenStep a sequence j).1 := by
      have hidx : i = (⟨2 * j.val, by omega⟩ : Fin (3 * (2 * m))) := Fin.ext hi
      rw [hidx, sequenceEdges_even a sequence j]
    rw [hv, pieriSequenceEdges_vertex a sequence _ j.isLt.le, he]
    exact (chosenStep_spec a sequence j).1
  · have hi : i.val = 2 * j.val + 1 := by dsimp only [j]; omega
    have hv := congrArg (fun k : ℕ =>
      monkPathVertex (pieriInitial a) (pieriSequenceEdges a sequence) k) hi
    have he : pieriSequenceEdges a sequence i = (chosenStep a sequence j).2 := by
      have hidx : i = (⟨2 * j.val + 1, by omega⟩ : Fin (3 * (2 * m))) := Fin.ext hi
      rw [hidx, sequenceEdges_odd a sequence j]
    rw [hv, sequence_vertex_odd, he]
    exact (chosenStep_spec a sequence j).2.1

/-- The chosen refinement consists entirely of upward Bruhat covers. -/
theorem pieriSequenceEdges_cover {m : ℕ} (a : AllocationIntervals m)
    (sequence : ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a))
    (i : Fin (3 * (2 * m))) :
    UpwardSwap (monkPathVertex (pieriInitial a) (pieriSequenceEdges a sequence) i.val)
      (pieriSequenceEdges a sequence i) := by
  have h := pieriSequenceEdges_monkStep a sequence i
  exact ⟨h.1, h.2.2.2⟩

/-- The chosen refinement ends at the prescribed target. -/
theorem pieriSequenceEdges_endpoint {m : ℕ} (a : AllocationIntervals m)
    (sequence : ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a)) :
    monkPathVertex (pieriInitial a) (pieriSequenceEdges a sequence) (3 * (2 * m)) =
      pieriTarget a := by
  have hi : 3 * (2 * m) = 2 * (pieriCuts a).length := by have hlen := cuts_length a; omega
  have h := congrArg (fun k : ℕ =>
    monkPathVertex (pieriInitial a) (pieriSequenceEdges a sequence) k) hi
  exact h.trans ((pieriSequenceEdges_vertex a sequence _ le_rfl).trans sequence.property.2.1)

/-- Alternating endpoint and intermediate vertices give the full backward Bruhat chain. -/
theorem pieriBackwardChain_spec {m : ℕ} (a : AllocationIntervals m)
    (sequence : ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a)) :
    let e := pieriSequenceEdges a sequence
    let π := monkPathVertex (pieriInitial a) e
    π (3 * (2 * m)) = pieriTarget a ∧ π 0 = pieriInitial a ∧
    (∀ k : Fin ((pieriCuts a).length + 1), π (2 * k.val) = sequence.val k) ∧
    ∀ i : Fin (3 * (2 * m)),
      UpwardSwap (π i.val) (e i) ∧
      π i.val = π (i.val + 1) * Equiv.swap (e i).1 (e i).2 := by
  dsimp only
  refine ⟨pieriSequenceEdges_endpoint a sequence, monkPathVertex_zero _ _, ?_, fun i =>
    ⟨pieriSequenceEdges_cover a sequence i, ?_⟩⟩
  · intro k
    exact pieriSequenceEdges_vertex a sequence k.val (Nat.le_of_lt_succ k.isLt)
  · have h : Equiv.swap (pieriSequenceEdges a sequence i).1 (pieriSequenceEdges a sequence i).2 *
        Equiv.swap (pieriSequenceEdges a sequence i).1 (pieriSequenceEdges a sequence i).2 = 1 :=
      Equiv.swap_swap _ _
    rw [monkPathVertex_succ _ _ i, mul_assoc, h, mul_one]

/-- Left multiplication by the initial inverse preserves each reverse transposition. -/
theorem pieriRelativeSequence_spec {m : ℕ} (a : AllocationIntervals m)
    (sequence : ColumnPieriSequence (pieriCuts a) (pieriInitial a) (pieriTarget a)) :
    let e := pieriSequenceEdges a sequence
    let π := monkPathVertex (pieriInitial a) e
    let relative := fun k => (pieriInitial a)⁻¹ * π k
    relative (3 * (2 * m)) = (pieriInitial a)⁻¹ * pieriTarget a ∧
    relative 0 = 1 ∧
    ∀ i : Fin (3 * (2 * m)),
      relative i.val = relative (i.val + 1) * Equiv.swap (e i).1 (e i).2 := by
  dsimp only
  obtain ⟨hw, hu, _, hstep⟩ := pieriBackwardChain_spec a sequence
  refine ⟨congrArg ((pieriInitial a)⁻¹ * ·) hw, ?_, fun i => ?_⟩
  · rw [hu, inv_mul_cancel]
  · rw [mul_assoc]
    exact congrArg ((pieriInitial a)⁻¹ * ·) (hstep i).2

end Sandwich
