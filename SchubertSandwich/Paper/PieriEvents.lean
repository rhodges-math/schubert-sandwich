import SchubertSandwich.Permanents.AllocationMatrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! # Events for the single-cycle Pieri construction

The marked job positions carry consecutive triples of values, with a final marked value after
them. Site dummies and tail triples receive all remaining values in their increasing order.
-/

namespace Sandwich

open Permanents

/-- The rank in the paper, with twice as many jobs as sites. -/
abbrev pieriRank (m : ℕ) : ℕ := 6 * (2 * m) + 3 * m + 1

/-- Job marks a,g,b; the final position; site dummies; and the appended dummy triples. -/
abbrev PieriEvent (m : ℕ) := (Fin (2 * m) × Fin 3) ⊕
  (Fin 1 ⊕ ((Fin m × Fin 3) ⊕ (Fin (2 * m) × Fin 3)))

/-- The prescribed initial values, with all unused values filled in order. -/
def pieriEventValues (m : ℕ) : PieriEvent m ≃ Fin (pieriRank m) :=
  ((finProdFinEquiv.sumCongr
    (((Equiv.refl (Fin 1)).sumCongr
      ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv).trans (finCongr (by
          dsimp only [pieriRank]
          omega))

/-- The job marks a,g,b have zero-based values 3i,3i+1,3i+2. -/
theorem pieriEventValues_job {m : ℕ} (job : Fin (2 * m)) (tag : Fin 3) :
    (pieriEventValues m (.inl (job, tag))).val = 3 * job.val + tag.val := by
  change tag.val + 3 * job.val = 3 * job.val + tag.val
  omega

/-- The final position carries the value immediately after the marked job triples. -/
theorem pieriEventValues_final (m : ℕ) :
    (pieriEventValues m (.inr (.inl 0))).val = 3 * (2 * m) := by
  change (2 * m) * 3 + 0 = 3 * (2 * m)
  omega

/-- Site dummies use the next values in site and within-site order. -/
theorem pieriEventValues_site {m : ℕ} (site : Fin m) (tag : Fin 3) :
    (pieriEventValues m (.inr (.inr (.inl (site, tag))))).val =
      3 * (2 * m) + 1 + 3 * site.val + tag.val := by
  change (2 * m) * 3 + (1 + (tag.val + 3 * site.val)) = _
  omega

/-- Tail dummy triples use the last remaining values in their prescribed order. -/
theorem pieriEventValues_tail {m : ℕ} (job : Fin (2 * m)) (tag : Fin 3) :
    (pieriEventValues m (.inr (.inr (.inr (job, tag))))).val =
      3 * (2 * m) + 1 + 3 * m + 3 * job.val + tag.val := by
  change (2 * m) * 3 + (1 + (m * 3 + (tag.val + 3 * job.val))) = _
  omega

/-- A coarse scan block and an index within it specify the event's position in the construction. -/
def pieriEventKeyParts {m : ℕ} (a : AllocationIntervals m) : PieriEvent m → ℕ × ℕ
  | .inl (job, tag) =>
      if tag.val = 0 then (4 * (a.left job).val, job.val)
      else if tag.val = 2 then (4 * (a.right job).val + 2, job.val)
      else (4 * m, job.val)
  | .inr (.inl _) => (4 * m + 2, 0)
  | .inr (.inr (.inl (site, tag))) =>
      if tag.val = 2 then (4 * site.val + 3, 0) else (4 * site.val + 1, tag.val)
  | .inr (.inr (.inr (job, tag))) => (4 * m + 1, 3 * job.val + tag.val)

/-- The initial value read from the event's coarse position block and local index. -/
def pieriKeyValue (m : ℕ) (key : ℕ × ℕ) : ℕ :=
  if key.1 < 4 * m then
    match key.1 % 4 with
    | 0 => 3 * key.2
    | 1 => 3 * (2 * m) + 1 + 3 * (key.1 / 4) + key.2
    | 2 => 3 * key.2 + 2
    | _ => 3 * (2 * m) + 1 + 3 * (key.1 / 4) + 2
  else if key.1 = 4 * m then 3 * key.2 + 1
  else if key.1 = 4 * m + 1 then 3 * (2 * m) + 1 + 3 * m + key.2
  else 3 * (2 * m)

end Sandwich
