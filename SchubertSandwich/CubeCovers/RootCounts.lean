import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Disjoint

/-! # Roots and finite cube slots

A cube with at most one root uses one upper slot; all other cubes use slots indexed by a
global bound on the number of roots. Disjoint interior certificates give an injection from lower
witnesses into a finite root set.
-/

namespace CubeCovers

open Set
open scoped Classical

/-- A finite root family injects into upper slots when good cubes contain at most one root. -/
theorem card_le_upper_of_slots {Roots Cubes : Type*} [Fintype Roots] {H : ℕ}
    (upper : Finset (Cubes × Fin H)) (cube : Roots → Cubes) (good : Cubes → Prop)
    (hcapacity : Fintype.card Roots ≤ H)
    (hgood : ∀ a b, good (cube a) → cube a = cube b → a = b)
    (haccept : ∀ a (j : Fin H), (good (cube a) → j.val = 0) → (cube a, j) ∈ upper) :
    Fintype.card Roots ≤ upper.card := by
  classical
  let e := Fintype.equivFin Roots
  let slot : Roots → Fin H := fun a =>
    if good (cube a) then
      ⟨0, lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨a⟩) hcapacity⟩
    else
      ⟨(e a).val, lt_of_lt_of_le (e a).isLt hcapacity⟩
  have hslot : ∀ a, good (cube a) → (slot a).val = 0 := by
    intro a ha
    simp only [slot, ha, ite_true]
  let f : Roots → {w // w ∈ upper} := fun a =>
    ⟨(cube a, slot a), haccept a (slot a) (hslot a)⟩
  have hinjective : Function.Injective f := by
    intro a b hab
    have hcube : cube a = cube b := congrArg (fun w => w.val.1) hab
    by_cases ha : good (cube a)
    · exact hgood a b ha hcube
    · have hb : ¬good (cube b) := by simpa only [← hcube] using ha
      have hslots := congrArg (fun w => w.val.2.val) hab
      have heq : (e a).val = (e b).val := by
        simpa only [f, slot, ha, hb, ite_false] using hslots
      exact e.injective (Fin.ext heq)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinjective

/-- Distinct disjoint root certificates inject a finite lower witness set into a finite root set. -/
theorem card_le_of_disjoint_roots {Cubes Source : Type*} (lower : Finset Cubes)
    (roots : Finset Source) (interiors : Cubes → Set Source)
    (hdisjoint : ∀ i ∈ lower, ∀ j ∈ lower, i ≠ j → Disjoint (interiors i) (interiors j))
    (hroot : ∀ i ∈ lower, ∃ x, x ∈ interiors i ∧ x ∈ roots) :
    lower.card ≤ roots.card := by
  classical
  let f : {i // i ∈ lower} → {x // x ∈ roots} := fun i =>
    ⟨Classical.choose (hroot i.val i.property),
      (Classical.choose_spec (hroot i.val i.property)).2⟩
  have hmem : ∀ i : {i // i ∈ lower}, (f i).val ∈ interiors i.val :=
    fun i => (Classical.choose_spec (hroot i.val i.property)).1
  have hinjective : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hd := hdisjoint i.val i.property j.val j.property hne
    exact Set.disjoint_left.mp hd (hmem i) (hij ▸ hmem j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinjective

end CubeCovers
