import SchubertSandwich.SchubertIntersections.RankInvariants
import SchubertSandwich.SchubertIntersections.FlagRankLoci
import SchubertSandwich.FlagVarieties.TypeA.Permutations.BruhatGraded

/-!
# Closed Bruhat rank bounds on analytic flags

The southwest rank upper bounds of a permutation define a closed flag locus.
On each affine cell they reduce to the carried rank-matrix Bruhat comparison.
Every other cell in this locus has strictly smaller dimension.

## Main definitions

* `rankBoundSet` is the locus defined by the southwest rank bounds.

## Main results

* `isClosed_rankBoundSet` gives analytic closedness.
* `cellFlag_mem_rankBoundSet_iff` identifies its affine cells by Bruhat comparison.
* `cell_dimension_lt_of_mem_rankBoundSet` bounds every other cell's dimension.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties FlagVarieties.Foundations Schubert Schubert.Geometry

/-- Complex flags satisfying the southwest rank upper bounds of a permutation. -/
def rankBoundSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Set (CoordinateFlag ℂ n) :=
  {P | ∀ p q : Fin n,
    Module.finrank ℂ ↥((P.step p.succ).toSubmodule ⊔ stdSpan ℂ n q.val) ≤
      q.val + FinPermutation.bruhatRank w p q}

/-- Each individual southwest rank upper bound is closed in the analytic flag topology. -/
theorem isClosed_flag_rankBound {n : ℕ} (p q : Fin n) (k : ℕ) :
    IsClosed {P : CoordinateFlag ℂ n |
      Module.finrank ℂ ↥((P.step p.succ).toSubmodule ⊔ stdSpan ℂ n q.val) ≤ k} := by
  have hpair : Continuous (fun P : CoordinateFlag ℂ n =>
      ((fieldFlagHomeomorph n) P, CompleteFlag.referenceFlag (K := ℂ) (n := n))) :=
    (fieldFlagHomeomorph n).continuous.prodMk continuous_const
  have hc := (isClosed_setOf_flag_sup_finrank_le p.succ q.castSucc k).preimage hpair
  change IsClosed {P : CoordinateFlag ℂ n |
    Module.finrank ℂ ↥((RingFlag.toFieldFlag P).step p.succ ⊔
      (CompleteFlag.referenceFlag (K := ℂ) (n := n)).step q.castSucc) ≤ k} at hc
  change IsClosed {P : CoordinateFlag ℂ n |
    Module.finrank ℂ ↥((P.step p.succ).toSubmodule ⊔ stdSpan ℂ n q.val) ≤ k} at hc
  exact hc

/-- The full southwest rank-bound locus is closed. -/
theorem isClosed_rankBoundSet {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsClosed (rankBoundSet w) := by
  simp only [rankBoundSet, Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun q => isClosed_flag_rankBound p q _

/-- An affine cell satisfies the bounds exactly when its permutation is below the bound. -/
theorem cellFlag_mem_rankBoundSet_iff {n : ℕ} (v w : Equiv.Perm (Fin n))
    (x : CellIndex v → ℂ) :
    cellFlag v x ∈ rankBoundSet w ↔ FinPermutation.StrongBruhatLE v w := by
  simp only [rankBoundSet, Set.mem_ofPred_eq, cellFlag_sum_finrank,
    FinPermutation.StrongBruhatLE, Nat.add_le_add_iff_left]

/-- Every flag satisfying the bounds belongs to a cell whose permutation is below the bound. -/
theorem exists_cellFlag_eq_of_mem_rankBoundSet {n : ℕ} (w : Equiv.Perm (Fin n))
    {P : CoordinateFlag ℂ n} (hP : P ∈ rankBoundSet w) :
    ∃ (v : Equiv.Perm (Fin n)) (x : CellIndex v → ℂ),
      FinPermutation.StrongBruhatLE v w ∧ cellFlag v x = P := by
  obtain ⟨v, x, hx⟩ := exists_cellFlag_eq P
  refine ⟨v, x, ?_, hx⟩
  apply (cellFlag_mem_rankBoundSet_iff v w x).mp
  rwa [hx]

/-- Any distinct cell satisfying the bounds has strictly smaller affine dimension. -/
theorem cell_dimension_lt_of_mem_rankBoundSet {n : ℕ} {v w : Equiv.Perm (Fin n)}
    (x : CellIndex v → ℂ) (h : cellFlag v x ∈ rankBoundSet w) (hne : v ≠ w) :
    Fintype.card (CellIndex v) < Fintype.card (CellIndex w) := by
  have hle := (cellFlag_mem_rankBoundSet_iff v w x).mp h
  rw [card_cellIndex, card_cellIndex]
  have hlength := FinPermutation.length_le_of_strongBruhatLE hle
  have hneq : FinPermutation.length v ≠ FinPermutation.length w := fun heq =>
    hne (FinPermutation.eq_of_strongBruhatLE_of_length_eq hle heq)
  exact lt_of_le_of_ne hlength hneq

end SchubertIntersections
