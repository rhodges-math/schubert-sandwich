import SchubertSandwich.Paper.PieriInput

/-! # Recognizing the separated column factors by their one-line entries -/

namespace Sandwich

open Schubert.FinPermutation

/-- A position within one three-position block. -/
def pieriBlockPosition {n : ℕ} (k : Fin (n - 2)) (slot : Fin 3) : Fin n :=
  ⟨k.val + slot.val, by have := k.isLt; have := slot.isLt; omega⟩

/-- The increasing adjacent pair has the indicated one-line rotation. -/
theorem pieriPairFactor_val {n : ℕ} (k : Fin (n - 2)) (i : Fin n) :
    (pieriPairFactor k i).val =
      if i.val = k.val then k.val + 1 else if i.val = k.val + 1 then k.val + 2
      else if i.val = k.val + 2 then k.val else i.val := by
  unfold pieriPairFactor
  rw [columnPieriFactor_apply_val _ (by simp)]
  simp only [Nat.add_sub_cancel]

/-- The support of the column factor is exactly its consecutive block. -/
theorem pieriPair_moves_iff {n : ℕ} (k : Fin (n - 2)) (i : Fin n) :
    pieriPairFactor k i ≠ i ↔ k.val ≤ i.val ∧ i.val < k.val + 3 := by
  rw [ne_eq, Fin.ext_iff, pieriPairFactor_val]
  split_ifs <;> omega

/-- The column rotation occurs at this start in the one-line permutation. -/
def IsPieriBlockPattern {n : ℕ} (v : Equiv.Perm (Fin n)) (k : Fin (n - 2)) : Prop :=
  (v (pieriBlockPosition k 0)).val = k.val + 1 ∧
    (v (pieriBlockPosition k 1)).val = k.val + 2 ∧ (v (pieriBlockPosition k 2)).val = k.val

/-- Two distinct observed column rotations have disjoint position blocks. -/
theorem pieriBlockPatterns_separated {n : ℕ} (v : Equiv.Perm (Fin n))
    {a b : Fin (n - 2)} (ha : IsPieriBlockPattern v a) (hb : IsPieriBlockPattern v b)
    (h : a.val < b.val) : a.val + 3 ≤ b.val := by
  by_contra hn
  have hcases : b.val = a.val + 1 ∨ b.val = a.val + 2 := by omega
  rcases hcases with he | he
  · have hp : pieriBlockPosition b 1 = pieriBlockPosition a 2 := Fin.ext (by
      change b.val + 1 = a.val + 2
      omega)
    have heq := hb.2.1
    rw [hp, ha.2.2] at heq
    omega
  · have hp : pieriBlockPosition b 0 = pieriBlockPosition a 2 := Fin.ext he
    have heq := hb.1
    rw [hp, ha.2.2] at heq
    omega

/-- Inside an observed block, its column factor agrees with the given permutation. -/
theorem pieriBlockPattern_apply {n : ℕ} (v : Equiv.Perm (Fin n)) (k : Fin (n - 2))
    (h : IsPieriBlockPattern v k) (i : Fin n) (hi : k.val ≤ i.val ∧ i.val < k.val + 3) :
    pieriPairFactor k i = v i := by
  apply Fin.ext
  rw [pieriPairFactor_val]
  have hn : i.val = k.val ∨ i.val = k.val + 1 ∨ i.val = k.val + 2 := by omega
  rcases hn with he | he | he
  · rw [ite_eq_left he, show i = pieriBlockPosition k 0 from Fin.ext he, h.1]
  · rw [ite_eq_right (by omega), ite_eq_left he,
      show i = pieriBlockPosition k 1 from Fin.ext he, h.2.1]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left he,
      show i = pieriBlockPosition k 2 from Fin.ext he, h.2.2]

end Sandwich
