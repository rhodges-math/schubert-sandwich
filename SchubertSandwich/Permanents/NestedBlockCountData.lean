import SchubertSandwich.Permanents.NestedBlocks
import Mathlib.Data.Fin.Tuple.Basic

/-! # Disjoint block families and successive choices

A bounded family records all chosen blocks at once. Removing its first
block enlarges the used set and gives the recursive choice data defining
a nested block run.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

universe u

variable {J : Type u} [Fintype J] [DecidableEq J]

/-- Disjoint capacity-sized blocks drawn from the eligible jobs outside a fixed used set. -/
abbrev NestedBlockFamily (allowed : ℕ → Finset J) (capacity : ℕ → ℕ)
    (used : Finset J) (start count : ℕ) :=
  {blocks : Fin count → Finset J //
    (∀ i, blocks i ⊆ allowed (start + i.val) \ used ∧
      (blocks i).card = capacity (start + i.val)) ∧
    ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)}

/-- The first block of a nonempty disjoint family is an eligible block choice. -/
def nestedFamilyHead {allowed : ℕ → Finset J} {capacity : ℕ → ℕ}
    {used : Finset J} {start count : ℕ}
    (blocks : NestedBlockFamily allowed capacity used start (count + 1)) :
    JobBlockChoice (allowed start \ used) (capacity start) :=
  ⟨blocks.val 0, by simpa only [Fin.val_zero, Nat.add_zero] using blocks.property.1 0⟩

/-- Removing the first block records it among the used jobs. -/
def nestedFamilyTail {allowed : ℕ → Finset J} {capacity : ℕ → ℕ}
    {used : Finset J} {start count : ℕ}
    (blocks : NestedBlockFamily allowed capacity used start (count + 1)) :
    NestedBlockFamily allowed capacity (used ∪ (nestedFamilyHead blocks).val)
      (start + 1) count := by
  refine ⟨fun i => blocks.val i.succ, ?_, ?_⟩
  · intro i
    have hi := blocks.property.1 i.succ
    refine ⟨?_, by simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using hi.2⟩
    intro job hj
    have hm := Finset.mem_sdiff.mp (hi.1 hj)
    apply Finset.mem_sdiff.mpr
    refine ⟨by simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using hm.1, ?_⟩
    intro hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact hm.2 hu
    · exact Finset.disjoint_left.mp
        (blocks.property.2 i.succ 0 (Fin.succ_ne_zero i)) hj hu
  · intro i j hij
    exact blocks.property.2 i.succ j.succ (fun h => hij (Fin.succ_injective _ h))

/-- Prepending a chosen block reconstructs a disjoint family. -/
def nestedFamilyCons {allowed : ℕ → Finset J} {capacity : ℕ → ℕ}
    {used : Finset J} {start count : ℕ}
    (head : JobBlockChoice (allowed start \ used) (capacity start))
    (tail : NestedBlockFamily allowed capacity (used ∪ head.val) (start + 1) count) :
    NestedBlockFamily allowed capacity used start (count + 1) := by
  refine ⟨Fin.cons head.val tail.val, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero, Fin.val_zero, Nat.add_zero] using head.property
    · have hj := tail.property.1 j
      refine ⟨?_, by simpa only [Fin.cons_succ, Fin.val_succ,
        Nat.add_assoc, Nat.add_comm 1] using hj.2⟩
      intro job hm
      have hjob := Finset.mem_sdiff.mp (hj.1 hm)
      apply Finset.mem_sdiff.mpr
      refine ⟨by simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using hjob.1, ?_⟩
      intro hu
      exact hjob.2 (Finset.mem_union_left _ hu)
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases (fun h => (h rfl).elim) (fun b _ => ?_) j
      apply Finset.disjoint_left.mpr
      intro job hhead htail
      exact (Finset.mem_sdiff.mp ((tail.property.1 b).1 htail)).2
        (Finset.mem_union_right _ hhead)
    · refine Fin.cases (fun _ => ?_) (fun b hab => ?_) j
      · apply Disjoint.symm
        apply Finset.disjoint_left.mpr
        intro job hhead htail
        exact (Finset.mem_sdiff.mp ((tail.property.1 a).1 htail)).2
          (Finset.mem_union_right _ hhead)
      · exact tail.property.2 a b (fun h => hab (congrArg Fin.succ h))

/-- A disjoint family decomposes into its first choice and its remaining family. -/
def nestedFamilyConsEquiv (allowed : ℕ → Finset J) (capacity : ℕ → ℕ)
    (used : Finset J) (start count : ℕ) :
    NestedBlockFamily allowed capacity used start (count + 1) ≃
      Σ chosen : JobBlockChoice (allowed start \ used) (capacity start),
        NestedBlockFamily allowed capacity (used ∪ chosen.val) (start + 1) count where
  toFun blocks := ⟨nestedFamilyHead blocks, nestedFamilyTail blocks⟩
  invFun choices := nestedFamilyCons choices.1 choices.2
  left_inv blocks := by
    apply Subtype.ext
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  right_inv choices := by
    rcases choices with ⟨⟨head, hhead⟩, ⟨tail, htail⟩⟩
    rfl

/-- Recording all blocks and choosing them successively give equivalent finite data. -/
def nestedBlockFamilyEquiv (allowed : ℕ → Finset J) (capacity : ℕ → ℕ)
    (used : Finset J) (start : ℕ) (count : ℕ) :
    NestedBlockFamily allowed capacity used start count ≃
      NestedBlockRun.{u, 0} allowed capacity used start count := by
  induction count generalizing used start with
  | zero =>
      refine ⟨fun _ => PUnit.unit, fun _ => ⟨Fin.elim0, ?_, ?_⟩, ?_, ?_⟩
      · exact fun i => Fin.elim0 i
      · exact fun i => Fin.elim0 i
      · intro blocks
        apply Subtype.ext
        exact funext (fun i => Fin.elim0 i)
      · intro x
        exact PUnit.ext _ _
  | succ count ih =>
      exact (nestedFamilyConsEquiv allowed capacity used start count).trans
        (Equiv.sigmaCongrRight fun chosen => ih (used ∪ chosen.val) (start + 1))

end Permanents
