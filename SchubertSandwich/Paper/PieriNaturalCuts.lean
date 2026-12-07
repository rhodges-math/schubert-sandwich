import SchubertSandwich.Paper.PieriNaturalRead

/-! # The executable cut reader

The first cuts come from the site dummy triples, followed by the appended job triples.
Counting events before the middle dummy recovers precisely its finite position.
-/

noncomputable section

namespace Sandwich

open Permanents

variable {m : ℕ} (a : AllocationIntervals m) (left right : ℕ → ℕ)
  (hleft : ∀ job : Fin (2 * m), left job.val = (a.left job).val)
  (hright : ∀ job : Fin (2 * m), right job.val = (a.right job).val)

include hleft hright

/-- The natural cut reader agrees with every site or appended-triple cut. -/
theorem pieriNaturalCut_eq (index : PieriCutIndex m) :
    pieriNaturalCut m left right (finSumFinEquiv index).val =
      (pieriCut a index).val := by
  have h := pieriNaturalPrefix_at_event a left right hleft hright
    (pieriCutDummy index 1)
  change _ = (pieriCutPosition a index).val
  change _ = (pieriNumbering a (pieriCutDummy index 1)).val
  rw [← h]
  cases index with
  | inl site =>
      have hi := site.isLt
      change pieriNaturalPrefix m left right
        (if site.val < m then (4 * site.val + 1) * pieriKeyBase m + 1 else _) = _
      rw [ite_eq_left hi]
      rfl
  | inr job =>
      have hi : ¬m + job.val < m := by omega
      change pieriNaturalPrefix m left right
        (if m + job.val < m then _ else
          (4 * m + 1) * pieriKeyBase m + 3 * (m + job.val - m) + 1) = _
      rw [ite_eq_right hi]
      congr 1
      change _ = (4 * m + 1) * pieriKeyBase m + (3 * job.val + 1)
      omega

end Sandwich
