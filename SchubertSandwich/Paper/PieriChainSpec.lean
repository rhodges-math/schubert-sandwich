import SchubertSandwich.Paper.PieriForwardCovers
import SchubertSandwich.Paper.PieriReverseRigidity

/-! # The prescribed and forced saturated Pieri chains -/

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- The prescribed job order and then the descending pairs of swaps with the final position. -/
def PieriPrescribedWord {m : ℕ} (a : AllocationIntervals m) (order : Equiv.Perm (Fin (2 * m)))
    (edges : Fin (3 * (2 * m)) → Fin (pieriRank m) × Fin (pieriRank m)) : Prop :=
  (∀ i : Fin (2 * m), edges ⟨i.val, by have := i.isLt; omega⟩ =
    (pieriOpening a (order i), pieriClosing a (order i))) ∧
  ∀ r : Fin (2 * m),
    edges ⟨2 * m + 2 * r.val, by have := r.isLt; omega⟩ =
      (pieriIntermediate a r.rev, pieriFinal a) ∧
    edges ⟨2 * m + 2 * r.val + 1, by have := r.isLt; omega⟩ =
      (pieriClosing a r.rev, pieriFinal a)

private theorem pieriForwardEdges_prescribed {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) :
    PieriPrescribedWord a order (pieriForwardEdges a order) := by
  refine ⟨pieriForwardEdges_first a order, fun r => ⟨?_, ?_⟩⟩
  · exact (pieriForwardEdges_last a order ⟨2 * r.val, by have := r.isLt; omega⟩).trans
      (pieriLastEdges_even a r)
  · simpa only [Nat.add_assoc] using
      (pieriForwardEdges_last a order ⟨2 * r.val + 1, by have := r.isLt; omega⟩).trans
        (pieriLastEdges_odd a r)

end Sandwich
