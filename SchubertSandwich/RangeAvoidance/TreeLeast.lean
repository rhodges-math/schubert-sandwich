import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-! # Least preimages over a finite ordered domain

One finite search operator is shared by postorder tree labeling and the reverse
walk. Its successful result is precisely a preimage with no smaller preimage;
failure means that the requested output is absent from the range.
-/

namespace RangeAvoidance

variable {α β : Type*} [Fintype α] [LinearOrder α] [DecidableEq β]

/-- The least preimage of an output, or failure when no preimage exists. -/
def leastPreimage (f : α → β) (b : β) : Option α :=
  let candidates := Finset.univ.filter (fun a => f a = b)
  if h : candidates.Nonempty then some (candidates.min' h) else none

/-- A least-preimage failure certifies that the requested output is excluded. -/
theorem leastPreimage_eq_none_iff (f : α → β) (b : β) :
    leastPreimage f b = none ↔ ∀ a, f a ≠ b := by
  dsimp only [leastPreimage]
  split_ifs with h
  · constructor
    · intro hnone
      cases hnone
    · intro hnone
      obtain ⟨a, ha⟩ := h
      exact False.elim (hnone a (Finset.mem_filter.mp ha).2)
  · constructor
    · intro _ a ha
      exact h ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    · intro _
      rfl

/-- Successful search means compatibility and the absence of any smaller compatible label. -/
theorem leastPreimage_eq_some_iff (f : α → β) (b : β) (a : α) :
    leastPreimage f b = some a ↔ f a = b ∧ ∀ c, c < a → f c ≠ b := by
  dsimp only [leastPreimage]
  split_ifs with h
  · constructor
    · intro ha
      have hmin : (Finset.univ.filter (fun a => f a = b)).min' h = a := Option.some.inj ha
      subst a
      refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ h)).2, ?_⟩
      intro c hc hfc
      have hcmem : c ∈ Finset.univ.filter (fun a => f a = b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfc⟩
      exact (not_le_of_gt hc) (Finset.min'_le _ c hcmem)
    · rintro ⟨ha, hleast⟩
      congr 1
      apply le_antisymm
      · exact Finset.min'_le _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      · by_contra hnot
        exact hleast _ (lt_of_not_ge hnot) (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · constructor
    · intro ha
      cases ha
    · rintro ⟨ha, _⟩
      exact False.elim (h ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)

end RangeAvoidance
