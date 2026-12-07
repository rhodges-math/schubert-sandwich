import SchubertSandwich.FlagVarieties.TypeA.Permutations.Bruhat
import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentSwaps

/-!
# Bruhat ranks under adjacent permutation swaps

An adjacent swap changes one Bruhat rank column or row. The rank formulas give Bruhat
inequalities for swaps at descents.
-/

namespace Schubert

namespace FinPermutation

variable {n : ℕ}


/-- The rank rows of an adjacent position swap agree away from the cut at
`a.left`. -/
theorem bruhatRank_rightAdjacentSwap_eq_of_ne
    (w : FinPermutation n) (a : AdjacentPosition n)
    (p q : Fin n) (hp : p ≠ a.left) :
    (w.rightAdjacentSwap a).bruhatRank p q = w.bruhatRank p q := by
  classical
  unfold bruhatRank
  apply Finset.card_equiv (adjacentTransposition a)
  intro k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [rightAdjacentSwap, Equiv.trans_apply, adjacentTransposition_le_iff a p k hp]


/-- Passing across one adjacent position adds exactly the indicator of the new
entry to every southwest rank number. -/
theorem bruhatRank_right_eq_left_add_ite
    (w : FinPermutation n) (a : AdjacentPosition n) (q : Fin n) :
    w.bruhatRank a.right q =
      w.bruhatRank a.left q + if q ≤ w a.right then 1 else 0 := by
  classical
  let R := Finset.univ.filter fun k : Fin n ↦ k ≤ a.right ∧ q ≤ w k
  let L := Finset.univ.filter fun k : Fin n ↦ k ≤ a.left ∧ q ≤ w k
  by_cases hq : q ≤ w a.right
  · have hset : R = insert a.right L := by
      ext k
      simp only [R, L, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      constructor
      · rintro ⟨hkr, hqk⟩
        by_cases hk : k = a.right
        · exact Or.inl hk
        · right
          refine ⟨?_, hqk⟩
          change k.1 ≤ a.left.1
          change k.1 ≤ a.left.1 + 1 at hkr
          have hkval : k.1 ≠ a.left.1 + 1 := by
            intro heq
            exact hk (Fin.ext heq)
          omega
      · rintro (rfl | ⟨hkl, hqk⟩)
        · exact ⟨le_rfl, hq⟩
        · exact ⟨hkl.trans a.left_lt_right.le, hqk⟩
    have hnotmem : a.right ∉ L := by
      simp [L, not_le_of_gt a.left_lt_right]
    simp [bruhatRank, R, L, hq, hset,
      Finset.card_insert_of_notMem hnotmem]
  · have hset : R = L := by
      ext k
      simp only [R, L, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hkr, hqk⟩
        refine ⟨?_, hqk⟩
        change k.1 ≤ a.left.1
        change k.1 ≤ a.left.1 + 1 at hkr
        have hkval : k.1 ≠ a.left.1 + 1 := by
          intro heq
          have hk : k = a.right := Fin.ext heq
          subst k
          exact hq hqk
        omega
      · rintro ⟨hkl, hqk⟩
        exact ⟨hkl.trans a.left_lt_right.le, hqk⟩
    simp [bruhatRank, R, L, hq, hset]

namespace AdjacentPosition

/-- The right endpoint of the adjacent position ending at `k` is `k`. -/
@[simp]
private theorem endingAt_right (k : Fin n) (hk : 0 < k.1) :
    (endingAt k hk).right = k := by
  apply Fin.ext
  exact Nat.sub_add_cancel (by omega : 1 ≤ k.1)

end AdjacentPosition

/-- Left multiplication by an adjacent transposition: exchange two adjacent
values wherever they occur. -/
def leftAdjacentSwap (w : FinPermutation n) (a : AdjacentPosition n) :
    FinPermutation n :=
  w.trans (adjacentTransposition a)

/-- A left adjacent swap exchanges the corresponding values of the permutation. -/
@[simp]
private theorem leftAdjacentSwap_apply
    (w : FinPermutation n) (a : AdjacentPosition n) (k : Fin n) :
    w.leftAdjacentSwap a k = adjacentTransposition a (w k) :=
  rfl

end FinPermutation

end Schubert
