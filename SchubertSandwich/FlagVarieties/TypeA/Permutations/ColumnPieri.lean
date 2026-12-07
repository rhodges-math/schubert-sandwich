import SchubertSandwich.FlagVarieties.TypeA.Permutations.MonkCovers

/-! # Two-box column steps in a finite symmetric group

Cut labels and positions are zero based. A column step consists of two
upward transpositions crossing the same cut, with different left endpoints.
Its endpoint is counted once, independently of the possible orderings of
the two transpositions.
-/

namespace Schubert.FinPermutation

/-- The adjacent product for the two-box column at a cut. The column rule uses
positive cut labels; at zero this total definition is the identity. -/
def columnPieriFactor {n : ℕ} (cut : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  adjacentTransposition (adjacentPositionOfIndex
    ⟨cut.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) cut.isLt⟩) *
      adjacentTransposition (adjacentPositionOfIndex cut)

/-- The column factor rotates the three positions immediately surrounding its cut. -/
theorem columnPieriFactor_apply {n : ℕ} (cut : Fin (n - 1)) (hcut : 0 < cut.val)
    (i : Fin n) :
    let a := (adjacentPositionOfIndex
      (⟨cut.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) cut.isLt⟩ : Fin (n - 1))).left
    let b := (adjacentPositionOfIndex cut).left
    let c := (adjacentPositionOfIndex cut).right
    columnPieriFactor cut i = if i = a then b else if i = b then c else if i = c then a else i := by
  let a := (adjacentPositionOfIndex
    (⟨cut.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) cut.isLt⟩ : Fin (n - 1))).left
  let b := (adjacentPositionOfIndex cut).left
  let c := (adjacentPositionOfIndex cut).right
  change columnPieriFactor cut i = if i = a then b else if i = b then c else if i = c then a else i
  have hab : a ≠ b := by
    intro h
    have hv : cut.val - 1 = cut.val := congrArg Fin.val h
    omega
  have hac : a ≠ c := by
    intro h
    have hv : cut.val - 1 = cut.val + 1 := congrArg Fin.val h
    omega
  have hbc : b ≠ c := (adjacentPositionOfIndex cut).left_ne_right
  have hpred : (adjacentPositionOfIndex
      (⟨cut.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) cut.isLt⟩ : Fin (n - 1))).right = b := by
    apply Fin.ext
    change cut.val - 1 + 1 = cut.val
    omega
  rw [columnPieriFactor]
  simp only [adjacentTransposition, Equiv.Perm.mul_apply]
  rw [hpred]
  change Equiv.swap a b (Equiv.swap b c i) =
    if i = a then b else if i = b then c else if i = c then a else i
  by_cases hi_a : i = a
  · subst i
    rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left, ite_eq_left rfl]
  by_cases hi_b : i = b
  · subst i
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc),
      ite_eq_right (Ne.symm hab), ite_eq_left rfl]
  by_cases hi_c : i = c
  · subst i
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right, ite_eq_right (Ne.symm hac),
      ite_eq_right (Ne.symm hbc), ite_eq_left rfl]
  rw [Equiv.swap_apply_of_ne_of_ne hi_b hi_c, Equiv.swap_apply_of_ne_of_ne hi_a hi_b,
    ite_eq_right hi_a, ite_eq_right hi_b, ite_eq_right hi_c]

/-- The natural-value formula for the three-cycle defining a column factor. -/
theorem columnPieriFactor_apply_val {n : ℕ} (cut : Fin (n - 1)) (hcut : 0 < cut.val)
    (i : Fin n) :
    (columnPieriFactor cut i).val =
      if i.val = cut.val - 1 then cut.val else if i.val = cut.val then cut.val + 1
      else if i.val = cut.val + 1 then cut.val - 1 else i.val := by
  have h := columnPieriFactor_apply cut hcut i
  dsimp only at h
  split_ifs at h with hp hb hc
  · have hpv : i.val = cut.val - 1 := congrArg Fin.val hp
    rw [h, ite_eq_left hpv]
    rfl
  · have hpv : i.val ≠ cut.val - 1 := fun he => hp (Fin.ext he)
    have hbv : i.val = cut.val := congrArg Fin.val hb
    rw [h, ite_eq_right hpv, ite_eq_left hbv]
    rfl
  · have hpv : i.val ≠ cut.val - 1 := fun he => hp (Fin.ext he)
    have hbv : i.val ≠ cut.val := fun he => hb (Fin.ext he)
    have hcv : i.val = cut.val + 1 := congrArg Fin.val hc
    rw [h, ite_eq_right hpv, ite_eq_right hbv, ite_eq_left hcv]
    rfl
  · have hpv : i.val ≠ cut.val - 1 := fun he => hp (Fin.ext he)
    have hbv : i.val ≠ cut.val := fun he => hb (Fin.ext he)
    have hcv : i.val ≠ cut.val + 1 := fun he => hc (Fin.ext he)
    rw [h, ite_eq_right hpv, ite_eq_right hbv, ite_eq_right hcv]

/-- An endpoint reached by two upward cut crossings with distinct left positions. -/
def ColumnPieriStep {n : ℕ} (cut : Fin (n - 1)) (x y : Equiv.Perm (Fin n)) : Prop :=
  ∃ first second : Fin n × Fin n,
    MonkStep cut x first ∧
    MonkStep cut (x * Equiv.swap first.1 first.2) second ∧
    first.1 ≠ second.1 ∧
    y = (x * Equiv.swap first.1 first.2) * Equiv.swap second.1 second.2

/-- Finite transposition search decides a two-box column endpoint. -/
instance columnPieriStepDecidable {n : ℕ} (cut : Fin (n - 1))
    (x y : Equiv.Perm (Fin n)) : Decidable (ColumnPieriStep cut x y) := by
  unfold ColumnPieriStep
  infer_instance

/-- The finite family of endpoint sequences for a list of two-box column factors. -/
abbrev ColumnPieriSequence {n : ℕ} (cuts : List (Fin (n - 1)))
    (u w : Equiv.Perm (Fin n)) :=
  {sequence : Fin (cuts.length + 1) → Equiv.Perm (Fin n) //
    sequence 0 = u ∧ sequence (Fin.last cuts.length) = w ∧
      ∀ j : Fin cuts.length,
        ColumnPieriStep (cuts.get j) (sequence j.castSucc) (sequence j.succ)}

end Schubert.FinPermutation
