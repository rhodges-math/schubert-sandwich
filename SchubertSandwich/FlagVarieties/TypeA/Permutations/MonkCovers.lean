import SchubertSandwich.FlagVarieties.TypeA.Permutations.CanonicalWords
import SchubertSandwich.FlagVarieties.TypeA.Permutations.BalancedWordLengths

/-! # Covers crossing a prescribed cut

Positions and cut labels are zero based. A transposition crosses cut k precisely when
its ordered endpoints satisfy p ≤ k < q; right multiplication exchanges those positions.
-/

namespace Schubert.FinPermutation

open Schubert

/-- An ordered transposition crosses the cut and raises inversion length by one. -/
def MonkStep {n : ℕ} (cut : Fin (n - 1)) (x : Equiv.Perm (Fin n))
    (edge : Fin n × Fin n) : Prop :=
  edge.1 < edge.2 ∧ edge.1.val ≤ cut.val ∧ cut.val < edge.2.val ∧
    length (x * Equiv.swap edge.1 edge.2) = length x + 1

/-- A strong Bruhat cover obtained by a transposition crossing the specified cut. -/
def MonkCover {n : ℕ} (cut : Fin (n - 1)) (x y : Equiv.Perm (Fin n)) : Prop :=
  ∃ edge : Fin n × Fin n, MonkStep cut x edge ∧ y = x * Equiv.swap edge.1 edge.2

/-- The sorted endpoints, cut test and inversion lengths give a decidable step predicate. -/
instance monkStepDecidable {n : ℕ} (cut : Fin (n - 1)) (x : Equiv.Perm (Fin n))
    (edge : Fin n × Fin n) : Decidable (MonkStep cut x edge) := by
  unfold MonkStep
  infer_instance

/-- The finite endpoint search gives a decidable crossing-cover predicate. -/
instance monkCoverDecidable {n : ℕ} (cut : Fin (n - 1)) (x y : Equiv.Perm (Fin n)) :
    Decidable (MonkCover cut x y) := by
  unfold MonkCover
  infer_instance

/-- A crossing cover raises inversion length by exactly one. -/
theorem MonkCover.length {n : ℕ} {cut : Fin (n - 1)} {x y : Equiv.Perm (Fin n)}
    (h : MonkCover cut x y) : length y = length x + 1 := by
  obtain ⟨edge, he, rfl⟩ := h
  exact he.2.2.2

/-- A crossing cover has distinct source and target permutations. -/
theorem MonkCover.ne {n : ℕ} {cut : Fin (n - 1)} {x y : Equiv.Perm (Fin n)}
    (h : MonkCover cut x y) : x ≠ y := by
  intro heq
  subst y
  have hl := h.length
  omega

/-- Multiplying values by the longest reversal reverses a crossing Bruhat cover. -/
theorem MonkCover.reverse {n : ℕ} {cut : Fin (n - 1)} {x y : Equiv.Perm (Fin n)}
    (h : MonkCover cut x y) : MonkCover cut (y.trans Fin.revPerm) (x.trans Fin.revPerm) := by
  obtain ⟨⟨p, q⟩, hstep, rfl⟩ := h
  have hswap : ((x * Equiv.swap p q).trans Fin.revPerm) * Equiv.swap p q =
      x.trans Fin.revPerm := by
    change (Fin.revPerm * (x * Equiv.swap p q)) * Equiv.swap p q = Fin.revPerm * x
    rw [← mul_assoc, Equiv.mul_swap_mul_self]
  refine ⟨(p, q), ⟨hstep.1, hstep.2.1, hstep.2.2.1, ?_⟩, hswap.symm⟩
  rw [hswap]
  change FinPermutation.length (x.trans Fin.revPerm) =
    FinPermutation.length ((x * Equiv.swap p q).trans Fin.revPerm) + 1
  have hx := length_trans_revPerm_add x
  have hy := length_trans_revPerm_add (x * Equiv.swap p q)
  have hs : FinPermutation.length (x * Equiv.swap p q) = FinPermutation.length x + 1 :=
    hstep.2.2.2
  omega

/-- An increasing pair is uniquely determined by its transposition. -/
theorem ordered_swap_injective {n : ℕ} {first second : Fin n × Fin n}
    (hf : first.1 < first.2) (hs : second.1 < second.2)
    (heq : Equiv.swap first.1 first.2 = Equiv.swap second.1 second.2) : first = second := by
  have hmoved : Equiv.swap second.1 second.2 first.1 ≠ first.1 := by
    rw [← heq, Equiv.swap_apply_left]
    exact ne_of_gt hf
  have hnmove : Equiv.swap first.1 first.2 second.1 ≠ second.1 := by
    rw [heq, Equiv.swap_apply_left]
    exact ne_of_gt hs
  have hp := Equiv.eq_or_eq_of_swap_apply_ne_self hmoved
  have hr := Equiv.eq_or_eq_of_swap_apply_ne_self hnmove
  have hleft : first.1 = second.1 := by
    rcases hp with hp | hp
    · exact hp
    · rcases hr with hr | hr <;> omega
  have hright : first.2 = second.2 := by
    have h := congrArg (fun p : Equiv.Perm (Fin n) => p first.1) heq
    simpa only [Equiv.swap_apply_left, hleft] using h
  exact Prod.ext hleft hright

/-- A crossing cover has exactly one sorted transposition witness. -/
theorem MonkCover.unique_edge {n : ℕ} {cut : Fin (n - 1)} {x y : Equiv.Perm (Fin n)}
    {first second : Fin n × Fin n}
    (hf : MonkStep cut x first) (hs : MonkStep cut x second)
    (hyf : y = x * Equiv.swap first.1 first.2)
    (hys : y = x * Equiv.swap second.1 second.2) : first = second := by
  apply ordered_swap_injective hf.1 hs.1
  exact mul_left_cancel (hyf.symm.trans hys)

/-- An adjacent ascent gives the crossing cover at its own cut. -/
theorem monkCover_adjacent_of_ascent {n : ℕ} (cut : Fin (n - 1)) (x : Equiv.Perm (Fin n))
    (hascent : x (adjacentPositionOfIndex cut).left < x (adjacentPositionOfIndex cut).right) :
    MonkCover cut x (rightAdjacentSwap x (adjacentPositionOfIndex cut)) := by
  let a := adjacentPositionOfIndex cut
  refine ⟨(a.left, a.right), ⟨a.left_lt_right, ?_, ?_, ?_⟩, rfl⟩
  · exact le_rfl
  · exact Nat.lt_succ_self cut.val
  · exact (length_rightAdjacentSwap_of_ascent x a hascent).symm

end Schubert.FinPermutation
