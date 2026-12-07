import SchubertSandwich.Permanents.ExactlyOneCNFBase

/-! # Counting assignments with unique fresh suffixes

Each encoding step adds only fresh variables. Restricting to the old width is the inverse
of adjoining the uniquely forced suffix.
-/

namespace Permanents

open Complexity.SAT

/-- Each old satisfying assignment has exactly one fresh suffix. Every satisfying extension
restricts to a satisfying old assignment. -/
structure AssignmentExtension (n fresh : ℕ) (P Q : Assignment → Prop) : Prop where
  /-- The new bits are uniquely prescribed for a satisfying old assignment. -/
  extend : ∀ a, a.length = n → P a →
    ∃! b : Assignment, b.length = fresh ∧ Q (a ++ b)
  /-- No suffix extends an old assignment that fails the original constraints. -/
  restrict : ∀ a b : Assignment, a.length = n → b.length = fresh → Q (a ++ b) → P a

/-- Appending two successive uniquely prescribed suffixes gives one uniquely prescribed suffix. -/
theorem AssignmentExtension.trans {n f g : ℕ} {P Q R : Assignment → Prop}
    (first : AssignmentExtension n f P Q)
    (second : AssignmentExtension (n + f) g Q R) :
    AssignmentExtension n (f + g) P R := by
  have factor (a b : Assignment) (ha : a.length = n) (hb : b.length = f + g)
      (h : R (a ++ b)) :
      let pre := b.take f
      let post := b.drop f
      pre.length = f ∧ post.length = g ∧ R ((a ++ pre) ++ post) ∧ Q (a ++ pre) := by
    dsimp only
    have hp : (b.take f).length = f := by
      rw [List.length_take, hb, min_eq_left (Nat.le_add_right _ _)]
    have hq : (b.drop f).length = g := by
      rw [List.length_drop, hb, Nat.add_sub_cancel_left]
    have he : R ((a ++ b.take f) ++ b.drop f) := by
      rw [List.append_assoc, List.take_append_drop]
      exact h
    exact ⟨hp, hq, he, second.restrict _ _ (by rw [List.length_append, ha, hp]) hq he⟩
  refine ⟨?_, ?_⟩
  · intro a ha hP
    obtain ⟨b, hb, hu⟩ := first.extend a ha hP
    have hab : (a ++ b).length = n + f := by rw [List.length_append, ha, hb.1]
    obtain ⟨c, hc, hv⟩ := second.extend (a ++ b) hab hb.2
    refine ⟨b ++ c, ⟨by rw [List.length_append, hb.1, hc.1], ?_⟩, ?_⟩
    · rw [← List.append_assoc]
      exact hc.2
    · intro d hd
      obtain ⟨hpre, hpost, hR, hQ⟩ := factor a d ha hd.1 hd.2
      have h₁ : d.take f = b := hu _ ⟨hpre, hQ⟩
      have h₂ : d.drop f = c := hv _ ⟨hpost, by rwa [h₁] at hR⟩
      rw [← h₁, ← h₂, List.take_append_drop]
  · intro a b ha hb hR
    obtain ⟨hpre, _, _, hQ⟩ := factor a b ha hb hR
    exact first.restrict a (b.take f) ha hpre hQ

/-- Changing equivalent old and new constraints preserves the extension behavior. -/
theorem AssignmentExtension.congr {n f : ℕ} {P P' Q Q' : Assignment → Prop}
    (h : AssignmentExtension n f P Q)
    (hp : ∀ a : Assignment, P a ↔ P' a) (hq : ∀ a : Assignment, Q a ↔ Q' a) :
    AssignmentExtension n f P' Q' where
  extend a ha hP := by
    obtain ⟨b, hb, hu⟩ := h.extend a ha ((hp a).mpr hP)
    exact ⟨b, ⟨hb.1, (hq _).mp hb.2⟩,
      fun c hc => hu c ⟨hc.1, (hq _).mpr hc.2⟩⟩
  restrict a b ha hb hQ := (hp _).mp (h.restrict a b ha hb ((hq _).mpr hQ))

/-- A unique fresh suffix for each old satisfying assignment gives a counting bijection. -/
noncomputable def assignmentExtensionEquiv
    (n fresh : ℕ) (P Q : Assignment → Prop)
    (extend : ∀ a, a.length = n → P a →
      ∃! b : Assignment, b.length = fresh ∧ Q (a ++ b))
    (restrict : ∀ a b : Assignment, a.length = n → b.length = fresh → Q (a ++ b) → P a) :
    {bits : Fin n → Bool // P (List.ofFn bits)} ≃
      {bits : Fin (n + fresh) → Bool // Q (List.ofFn bits)} := by
  classical
  refine (exactSatisfyingLists n P).trans (?_ :
    {a : Assignment // a.length = n ∧ P a} ≃
      {a : Assignment // a.length = n + fresh ∧ Q a}) |>.trans
        (exactSatisfyingLists (n + fresh) Q).symm
  let suffix (a : {a : Assignment // a.length = n ∧ P a}) : Assignment :=
    Classical.choose (ExistsUnique.exists (extend a.val a.property.1 a.property.2))
  have hs (a : {a : Assignment // a.length = n ∧ P a}) :
      (suffix a).length = fresh ∧ Q (a.val ++ suffix a) :=
    Classical.choose_spec (ExistsUnique.exists (extend a.val a.property.1 a.property.2))
  have takeLen (a : {a : Assignment // a.length = n + fresh ∧ Q a}) :
      (a.val.take n).length = n := by
    rw [List.length_take, a.property.1, min_eq_left (Nat.le_add_right _ _)]
  have dropLen (a : {a : Assignment // a.length = n + fresh ∧ Q a}) :
      (a.val.drop n).length = fresh := by
    rw [List.length_drop, a.property.1, Nat.add_sub_cancel_left]
  refine
    { toFun := fun a => ⟨a.val ++ suffix a,
        by simp only [List.length_append, a.property.1, (hs a).1], (hs a).2⟩
      invFun := fun a => ⟨a.val.take n, takeLen a, restrict _ _ (takeLen a) (dropLen a)
        (by rw [List.take_append_drop]; exact a.property.2)⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro a
    apply Subtype.ext
    change (a.val ++ suffix a).take n = a.val
    calc
      _ = (a.val ++ suffix a).take a.val.length :=
        congrArg (fun k => (a.val ++ suffix a).take k) a.property.1.symm
      _ = a.val := List.take_left
  · intro a
    let old : {a : Assignment // a.length = n ∧ P a} :=
      ⟨a.val.take n, takeLen a, restrict _ _ (takeLen a) (dropLen a)
        (by rw [List.take_append_drop]; exact a.property.2)⟩
    have hq : Q (old.val ++ a.val.drop n) := by
      change Q (a.val.take n ++ a.val.drop n)
      rw [List.take_append_drop]
      exact a.property.2
    have he := (extend old.val old.property.1 old.property.2).unique
      (hs old) ⟨dropLen a, hq⟩
    apply Subtype.ext
    change a.val.take n ++ suffix old = a.val
    rw [he, List.take_append_drop]

end Permanents
