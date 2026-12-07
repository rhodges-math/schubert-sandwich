import SchubertSandwich.Permanents.OrientationIntervalSize
import SchubertSandwich.Permanents.AllocationMatrix
import SchubertSandwich.Permanents.AllocationRelabel

/-! # Capacity-two intervals with consecutive job labels

The half-open graph intervals become inclusive intervals by subtracting one from the upper
endpoint. A bijective job numbering preserves their allocation count and its orientation residue.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

/-- Put the graph's final nonempty intervals in the prescribed consecutive job order. -/
def orientationAllocationIntervals {V E s : ℕ} (hs : 0 < s)
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ)
    (horder : ∀ edge, (endpoints edge).1 < (endpoints edge).2)
    (numbering : OrientationTwoJob (E := E) s b ≃ Fin (2 * (V * (2 * s)))) :
    AllocationIntervals (V * (2 * s)) where
  left job := ⟨orientationTwoLeft s endpoints (numbering.symm job),
    (orientationTwo_nonempty hs endpoints b horder _).trans_le
      (orientationTwoRight_le s endpoints _)⟩
  right job := ⟨orientationTwoRight s endpoints (numbering.symm job) - 1, by
    have hnonempty := orientationTwo_nonempty hs endpoints b horder (numbering.symm job)
    have hbound := orientationTwoRight_le s endpoints (numbering.symm job)
    omega⟩
  ordered job := by
    have hnonempty := orientationTwo_nonempty hs endpoints b horder (numbering.symm job)
    change orientationTwoLeft s endpoints (numbering.symm job) ≤
      orientationTwoRight s endpoints (numbering.symm job) - 1
    omega

/-- Inclusive numbered intervals allow exactly the original finite sites of each graph job. -/
theorem orientationAllocationIntervals_allowed {V E s : ℕ} (hs : 0 < s)
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ)
    (horder : ∀ edge, (endpoints edge).1 < (endpoints edge).2)
    (numbering : OrientationTwoJob (E := E) s b ≃ Fin (2 * (V * (2 * s))))
    (job : Fin (2 * (V * (2 * s)))) (site : Fin (V * (2 * s))) :
    (orientationAllocationIntervals hs endpoints b horder numbering).allowed job site ↔
      orientationTwoAllowed s endpoints b (numbering.symm job) site := by
  rw [orientationTwoAllowed_iff]
  have hnonempty := orientationTwo_nonempty hs endpoints b horder (numbering.symm job)
  change (orientationTwoLeft s endpoints (numbering.symm job) ≤ site.val ∧
      site.val ≤ orientationTwoRight s endpoints (numbering.symm job) - 1) ↔ _
  omega

/-- Renumbering and replacing half-open endpoints preserve the complete allocation set. -/
def orientationIntervalAllocationEquiv {V E s : ℕ} (hs : 0 < s)
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ)
    (horder : ∀ edge, (endpoints edge).1 < (endpoints edge).2)
    (numbering : OrientationTwoJob (E := E) s b ≃ Fin (2 * (V * (2 * s)))) :
    CapacityAllocation (orientationTwoAllowed s endpoints b) (fun _ => 2) ≃
      (orientationAllocationIntervals hs endpoints b horder numbering).Allocation :=
  (capacityAllocationJobEquiv numbering (orientationTwoAllowed s endpoints b) (fun _ => 2)).trans
    (Equiv.subtypeEquivRight (fun assignment => by
      apply and_congr_left
      intro _
      apply forall_congr'
      intro job
      exact (orientationAllocationIntervals_allowed hs endpoints b horder numbering
        job (assignment job)).symm))

/-- The consecutive interval allocation count has the graph's orientation residue. -/
theorem orientationAllocationIntervals_congr {V E s : ℕ} (hs : 0 < s) (L : ℕ)
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ)
    (hcross : ∀ edge, (endpoints edge).1.val < L ∧ L ≤ (endpoints edge).2.val)
    (hb : ∀ v, b v ≤ 2) (hdegree : ∀ v, orientationDegree endpoints v - b v ≤ 2)
    (hbalance : ∑ v, b v = E) (heven : Even (∑ v : Fin V, if v.val < L then b v else 0))
    (numbering : OrientationTwoJob (E := E) s b ≃ Fin (2 * (V * (2 * s)))) :
    let horder : ∀ edge, (endpoints edge).1 < (endpoints edge).2 := fun edge => by
      change (endpoints edge).1.val < (endpoints edge).2.val
      exact lt_of_lt_of_le (hcross edge).1 (hcross edge).2
    Nat.ModEq (2 ^ s)
      (orientationAllocationIntervals hs endpoints b horder numbering).count
      (orientationCount endpoints b) := by
  dsimp only
  rw [AllocationIntervals.count,
    ← Nat.card_congr (orientationIntervalAllocationEquiv hs endpoints b _ numbering)]
  exact orientationTwo_congr hs L endpoints b hcross hb hdegree hbalance heven

end Permanents
