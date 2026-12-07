import SchubertSandwich.Paper.PieriEventOrder

/-! # Numbering the single-cycle Pieri positions

The increasing enumeration of the event keys is the position scan of Section 2.2. Job marks,
site cuts and the appended cuts are selected from this one numbering.
-/

noncomputable section

namespace Sandwich

open Permanents
open scoped Classical

/-- The finite set of all position keys of the construction. -/
def pieriKeyRange {m : ℕ} (a : AllocationIntervals m) : Finset ℕ :=
  Finset.univ.image (pieriEventKey a)

private theorem card_pieriKeyRange {m : ℕ} (a : AllocationIntervals m) :
    (pieriKeyRange a).card = pieriRank m := by
  rw [pieriKeyRange, Finset.card_image_of_injective _ (pieriEventKey_injective a),
    Finset.card_univ]
  exact (Fintype.card_congr (pieriEventValues m)).trans (Fintype.card_fin _)

private def eventKeyRangeEquiv {m : ℕ} (a : AllocationIntervals m) :
    PieriEvent m ≃ ↥(pieriKeyRange a) :=
  Equiv.ofBijective
    (fun event => ⟨pieriEventKey a event, Finset.mem_image.mpr
      ⟨event, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => pieriEventKey_injective a (congrArg Subtype.val h), by
      intro key
      obtain ⟨event, _, hkey⟩ := Finset.mem_image.mp key.property
      exact ⟨event, Subtype.ext hkey⟩⟩

/-- The increasing position numbering of all marked and unused events. -/
def pieriNumbering {m : ℕ} (a : AllocationIntervals m) : PieriEvent m ≃ Fin (pieriRank m) :=
  (eventKeyRangeEquiv a).trans ((pieriKeyRange a).orderIsoOfFin (card_pieriKeyRange a)).symm.toEquiv

/-- Position comparisons are precisely comparisons of the scan keys. -/
theorem pieriNumbering_lt_iff {m : ℕ} (a : AllocationIntervals m) (left right : PieriEvent m) :
    pieriNumbering a left < pieriNumbering a right ↔ pieriEventKey a left < pieriEventKey a right :=
  ((pieriKeyRange a).orderIsoOfFin (card_pieriKeyRange a)).symm.lt_iff_lt

/-- The position a_i of the first endpoint of a job. -/
def pieriOpening {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) : Fin (pieriRank m) :=
  pieriNumbering a (.inl (job, 0))

/-- The position b_i of the second endpoint of a job. -/
def pieriClosing {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) : Fin (pieriRank m) :=
  pieriNumbering a (.inl (job, 2))

/-- The appended position g_i between the main scan and the final cuts. -/
def pieriIntermediate {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    Fin (pieriRank m) := pieriNumbering a (.inl (job, 1))

/-- The final position h. -/
def pieriFinal {m : ℕ} (a : AllocationIntervals m) : Fin (pieriRank m) :=
  pieriNumbering a (.inr (.inl 0))

/-- The first m cuts belong to the sites, and the last d cuts are appended triples. -/
abbrev PieriCutIndex (m : ℕ) := Fin m ⊕ Fin (2 * m)

/-- Dummy events before, at and after each cut, selected by a tag 0,1,2. -/
def pieriCutDummy {m : ℕ} (index : PieriCutIndex m) (tag : Fin 3) : PieriEvent m :=
  match index with
  | .inl site => .inr (.inr (.inl (site, tag)))
  | .inr job => .inr (.inr (.inr (job, tag)))

/-- The natural position of the marked second dummy of a site or appended triple. -/
def pieriCutPosition {m : ℕ} (a : AllocationIntervals m) (index : PieriCutIndex m) :
    Fin (pieriRank m) := pieriNumbering a (pieriCutDummy index 1)

end Sandwich
