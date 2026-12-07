import SchubertSandwich.FlagVarieties.TypeA.Permutations.ReducedSubwords

/-! # A Bruhat step of length one is a transposition -/

namespace Schubert.FinPermutation

private theorem sublist_eq_delete_one {α : Type*} {xs ys : List α}
    (h : xs.Sublist ys) (hlen : ys.length = xs.length + 1) :
    ∃ before a after, xs = before ++ after ∧ ys = before ++ a :: after := by
  induction h with
  | slnil => simp at hlen
  | @cons small large a h =>
      have heq : small = large := h.eq_of_length (by
        simp only [List.length_cons] at hlen
        omega)
      exact ⟨[], a, large, heq, rfl⟩
  | @cons_cons small large a h ih =>
      have htail : large.length = small.length + 1 := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨before, b, after, hx, hy⟩ := ih htail
      exact ⟨a :: before, b, after, congrArg (a :: ·) hx, congrArg (a :: ·) hy⟩

private theorem adjacentWord_mul_product {n : ℕ} (A : List (AdjacentPosition n))
    (g : Equiv.Perm (Fin n)) :
    applyRightAdjacentWord A g = g * (A.map adjacentTransposition).prod := by
  induction A generalizing g with
  | nil => simp only [applyRightAdjacentWord_nil, List.map_nil, List.prod_nil, mul_one]
  | cons a tail ih =>
      rw [applyRightAdjacentWord_cons, ih, List.map_cons, List.prod_cons]
      change g * adjacentTransposition a * (tail.map adjacentTransposition).prod = _
      exact mul_assoc _ _ _

/-- Bruhat-comparable permutations of consecutive inversion lengths differ by swapping two
ordered positions. The reduced lower word omits one letter of the upper word. -/
theorem exists_swap_of_bruhat_cover {n : ℕ} {y w : Equiv.Perm (Fin n)} (h : y ≤ᴮ w)
    (hlen : length w = length y + 1) :
    ∃ p q : Fin n, p < q ∧ w = y * Equiv.swap p q := by
  let A := (canonicalReducedWord w).map adjacentPositionOfIndex
  let e := Equiv.refl (Fin n)
  have hA : applyRightAdjacentWord A e = w := canonicalReducedWord_product w
  have hlenA : A.length = length w := by
    simp only [A, List.length_map, canonicalReducedWord_length]
  have hrel : y ≤ᴮ applyRightAdjacentWord A e := hA.symm ▸ h
  obtain ⟨L, hsub, hL, hlenL⟩ := exists_reduced_adjacent_subword A
    (by rw [hA, hlenA]) hrel
  obtain ⟨before, a, after, hshort, hlong⟩ :=
    sublist_eq_delete_one hsub (by rw [hlenA, hlenL, hlen])
  let P := (before.map adjacentTransposition).prod
  let Q := (after.map adjacentTransposition).prod
  have hyprod : y = P * Q := by
    rw [← hL, hshort, adjacentWord_mul_product, List.map_append, List.prod_append]
    exact one_mul _
  have hwprod : w = P * (adjacentTransposition a * Q) := by
    rw [← hA, hlong, adjacentWord_mul_product, List.map_append, List.map_cons,
      List.prod_append, List.prod_cons]
    exact one_mul _
  let p := Q.symm a.left
  let q := Q.symm a.right
  have hpq : p ≠ q := Q.symm.injective.ne a.left_ne_right
  have hswap : Q * Equiv.swap p q = adjacentTransposition a * Q := by
    simpa only [p, q, adjacentTransposition, Equiv.apply_symm_apply] using
      Equiv.mul_swap_eq_swap_mul Q p q
  have heq : w = y * Equiv.swap p q := by
    calc
      w = P * (adjacentTransposition a * Q) := hwprod
      _ = P * (Q * Equiv.swap p q) := congrArg (P * ·) hswap.symm
      _ = (P * Q) * Equiv.swap p q := (mul_assoc _ _ _).symm
      _ = y * Equiv.swap p q := by rw [hyprod]
  rcases lt_or_gt_of_ne hpq with hp | hq
  · exact ⟨p, q, hp, heq⟩
  · exact ⟨q, p, hq, by rwa [Equiv.swap_comm q p]⟩

end Schubert.FinPermutation
