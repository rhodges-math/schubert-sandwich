import SchubertSandwich.CubeCovers.BitCounts
import SchubertSandwich.CubeCovers.OrderedWitnesses
import SchubertSandwich.RangeAvoidance.Iteration

/-! # Ordered lists of fixed-width accepting witnesses

An exact-width vector and its Boolean coordinate function have the same materialized
word. Transporting the finite accepted set therefore preserves both its count and
the increasing-list characterization of a positive threshold.
-/

namespace Sandwich

open CubeCovers

/-- A count threshold is witnessed by a strictly ordered list of accepting exact-width words. -/
theorem le_acceptedBits_card_iff_ordered (predicate : List Bool → Bool) (width count : ℕ) :
    count ≤ (acceptedBits predicate width).card ↔
      ∃ witnesses : List (List.Vector Bool width), witnesses.length = count ∧
        witnesses.Pairwise (· < ·) ∧ ∀ w ∈ witnesses, predicate w.val = true := by
  classical
  let e := (Equiv.vectorEquivFin Bool width).symm
  let words := (acceptedBits predicate width).map e.toEmbedding
  have hmem (w : List.Vector Bool width) : w ∈ words ↔ predicate w.val = true := by
    constructor
    · intro hw
      obtain ⟨bits, hbits, rfl⟩ := Finset.mem_map.mp hw
      change predicate (List.Vector.ofFn bits).toList = true
      rw [List.Vector.toList_ofFn]
      exact (mem_acceptedBits _ _ _).mp hbits
    · intro hw
      apply Finset.mem_map.mpr
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      apply (mem_acceptedBits _ _ _).mpr
      change predicate (List.ofFn w.get) = true
      rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
      exact hw
  have hcard : words.card = (acceptedBits predicate width).card := Finset.card_map _
  rw [← hcard, le_card_iff_exists_ordered_witnesses]
  constructor
  · rintro ⟨witnesses, hlength, horder, haccepted⟩
    exact ⟨witnesses, hlength, horder, fun w hw => (hmem w).mp (haccepted w hw)⟩
  · rintro ⟨witnesses, hlength, horder, haccepted⟩
    exact ⟨witnesses, hlength, horder, fun w hw => (hmem w).mpr (haccepted w hw)⟩

end Sandwich
