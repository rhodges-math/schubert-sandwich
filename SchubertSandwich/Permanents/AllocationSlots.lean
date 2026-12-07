import SchubertSandwich.Permanents.BlockRowEquiv
import SchubertSandwich.Permanents.Permanent
import Mathlib.SetTheory.Cardinal.Finite

/-! # Allocations and labelled places

An allocation sends each labelled job to an allowed site and fills its prescribed capacity.
Labelling the places at a site decorates that site's fibre by a bijection to a finite ordinal.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {J S : Type*} [Fintype J] [Fintype S]

/-- Assignments to allowed sites with exactly the prescribed number of jobs at each site. -/
abbrev CapacityAllocation (allowed : J → S → Prop) (capacity : S → ℕ) :=
  {a : J → S // (∀ j, allowed j (a j)) ∧
    ∀ s, Nat.card {j // a j = s} = capacity s}

/-- A matching to the individually labelled places at the allowed sites. -/
abbrev SlotMatching (allowed : J → S → Prop) (capacity : S → ℕ) :=
  {e : J ≃ (Σ s, Fin (capacity s)) // ∀ j, allowed j (e j).1}

private def slotAssignment {allowed : J → S → Prop} {capacity : S → ℕ}
    (e : SlotMatching allowed capacity) (j : J) : S := (e.val j).1

private def slotOrdered {allowed : J → S → Prop} {capacity : S → ℕ}
    (e : SlotMatching allowed capacity) :
    (Σ s, {j // slotAssignment e j = s}) ≃ (Σ s, Fin (capacity s)) :=
  (Equiv.sigmaFiberEquiv (slotAssignment e)).trans e.val

private def slotFiber {allowed : J → S → Prop} {capacity : S → ℕ}
    (e : SlotMatching allowed capacity) (s : S) :
    {j // slotAssignment e j = s} ≃ Fin (capacity s) :=
  blockFiberEquiv (slotOrdered e) (fun ⟨_, _, hj⟩ => hj) s

private def forgetSlots {allowed : J → S → Prop} {capacity : S → ℕ}
    (e : SlotMatching allowed capacity) : CapacityAllocation allowed capacity :=
  ⟨slotAssignment e, e.property, fun s => Nat.card_eq_of_equiv_fin (slotFiber e s)⟩

private def joinSlots {allowed : J → S → Prop} {capacity : S → ℕ}
    (a : CapacityAllocation allowed capacity)
    (labels : ∀ s, {j // a.val j = s} ≃ Fin (capacity s)) :
    SlotMatching allowed capacity :=
  ⟨(Equiv.sigmaFiberEquiv a.val).symm.trans (Equiv.sigmaCongrRight labels), a.property.1⟩

/-- Forgetting place labels gives an allocation together with its independent fibre labels. -/
def slotMatchingEquiv (allowed : J → S → Prop) (capacity : S → ℕ) :
    SlotMatching allowed capacity ≃
      Σ a : CapacityAllocation allowed capacity,
        ∀ s, {j // a.val j = s} ≃ Fin (capacity s) where
  toFun e := ⟨forgetSlots e, slotFiber e⟩
  invFun a := joinSlots a.1 a.2
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    change (⟨slotAssignment e j, slotFiber e (slotAssignment e j) ⟨j, rfl⟩⟩ :
      Sigma (fun s => Fin (capacity s))) = e.val j
    exact blockFiberEquiv_mk (slotOrdered e) (fun ⟨_, _, hj⟩ => hj)
      (slotAssignment e j) ⟨j, rfl⟩
  right_inv a := by
    rcases a with ⟨a, labels⟩
    have ha : forgetSlots (joinSlots a labels) = a := by apply Subtype.ext; rfl
    refine Sigma.ext ha ?_
    apply heq_of_eq
    funext s
    apply Equiv.ext
    intro j
    have h := blockFiberEquiv_mk (slotOrdered (joinSlots a labels))
      (fun ⟨_, _, hj⟩ => hj) s j
    rcases j with ⟨j, hj⟩
    change a.val j = s at hj
    subst s
    change (⟨a.val j, slotFiber (joinSlots a labels) (a.val j) ⟨j, rfl⟩⟩ :
      Sigma (fun s => Fin (capacity s))) = ⟨a.val j, labels (a.val j) ⟨j, rfl⟩⟩ at h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- Labelling all places multiplies the allocation count by the product of capacity factorials. -/
theorem card_slotMatching (allowed : J → S → Prop) (capacity : S → ℕ) :
    Nat.card (SlotMatching allowed capacity) =
      Nat.card (CapacityAllocation allowed capacity) * ∏ s, (capacity s).factorial := by
  rw [Nat.card_congr (slotMatchingEquiv allowed capacity), Nat.card_sigma]
  have hlabels (a : CapacityAllocation allowed capacity) :
      Nat.card (∀ s, {j // a.val j = s} ≃ Fin (capacity s)) =
        ∏ s, (capacity s).factorial := by
    rw [Nat.card_pi]
    apply Finset.prod_congr rfl
    intro s _
    let e : {j // a.val j = s} ≃ Fin (capacity s) :=
      (Fintype.equivFin _).trans (finCongr (by
        simpa only [Nat.card_eq_fintype_card] using a.property.2 s))
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv e]
    rw [← Nat.card_eq_fintype_card, a.property.2 s]
  simp only [hlabels, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Nat.cast_id]

end Permanents
