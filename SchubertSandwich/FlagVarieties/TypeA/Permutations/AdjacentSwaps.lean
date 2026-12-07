import SchubertSandwich.FlagVarieties.TypeA.Permutations.Bruhat

/-!
# Adjacent positions and adjacent permutation swaps

Adjacent positions define swaps of positions and swaps of values in every finite rank. Their
order criteria describe descents and the effect on comparisons.
-/

namespace Schubert

namespace FinPermutation

variable {n : ℕ}

/-- A position of `Fin n` which has an immediate right neighbor. -/
structure AdjacentPosition (n : ℕ) where
  /-- The left member of the adjacent pair. -/
  left : Fin n
  hasRight : left.1 + 1 < n

/-- An adjacent pair of positions is determined by its left endpoint. -/
@[ext]
theorem AdjacentPosition.ext {a b : AdjacentPosition n}
    (h : a.left = b.left) : a = b := by
  cases a
  cases b
  cases h
  rfl

namespace AdjacentPosition

/-- The immediate right neighbor of an adjacent position. -/
def right (a : AdjacentPosition n) : Fin n :=
  ⟨a.left.1 + 1, a.hasRight⟩

/-- The right endpoint of an adjacent pair has index one greater than the left endpoint. -/
@[simp]
theorem right_val (a : AdjacentPosition n) : a.right.1 = a.left.1 + 1 :=
  rfl

/-- The left endpoint of an adjacent pair precedes its right endpoint. -/
theorem left_lt_right (a : AdjacentPosition n) : a.left < a.right := by
  exact Nat.lt_succ_self a.left.1

/-- The two endpoints of an adjacent pair are distinct. -/
theorem left_ne_right (a : AdjacentPosition n) : a.left ≠ a.right :=
  a.left_lt_right.ne

/-- The adjacent position whose right endpoint is a given nonzero position. -/
def endingAt (k : Fin n) (hk : 0 < k.1) : AdjacentPosition n where
  left := ⟨k.1 - 1, by omega⟩
  hasRight := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k.1)]
    exact k.2


end AdjacentPosition

/-- The adjacent transposition exchanging `a.left` and `a.right`. -/
def adjacentTransposition (a : AdjacentPosition n) : FinPermutation n :=
  Equiv.swap a.left a.right

/-- Right multiplication by an adjacent transposition: exchange the entries
at two adjacent positions. -/
def rightAdjacentSwap (w : FinPermutation n) (a : AdjacentPosition n) :
    FinPermutation n :=
  (adjacentTransposition a).trans w


/-- Right multiplication by an adjacent transposition moves the right value to the left
position. -/
@[simp]
theorem rightAdjacentSwap_apply_left
    (w : FinPermutation n) (a : AdjacentPosition n) :
    w.rightAdjacentSwap a a.left = w a.right := by
  simp [rightAdjacentSwap, adjacentTransposition, Equiv.swap_apply_left]

/-- Right multiplication by an adjacent transposition moves the left value to the right
position. -/
@[simp]
theorem rightAdjacentSwap_apply_right
    (w : FinPermutation n) (a : AdjacentPosition n) :
    w.rightAdjacentSwap a a.right = w a.left := by
  simp [rightAdjacentSwap, adjacentTransposition, Equiv.swap_apply_right]

/-- An adjacent right swap fixes values at every position outside its two endpoints. -/
theorem rightAdjacentSwap_apply_of_ne
    (w : FinPermutation n) (a : AdjacentPosition n) (k : Fin n)
    (hleft : k ≠ a.left) (hright : k ≠ a.right) :
    w.rightAdjacentSwap a k = w k := by
  simp [rightAdjacentSwap, adjacentTransposition,
    Equiv.swap_apply_of_ne_of_ne hleft hright]


/-- The descent predicate at `a.left` is the usual adjacent
inequality. -/
theorem hasDescent_left_iff
    (w : FinPermutation n) (a : AdjacentPosition n) :
    w.HasDescent a.left ↔ w a.right < w a.left := by
  constructor
  · rintro ⟨j, hj, hdesc⟩
    have hja : j = a.right := Fin.ext hj
    simpa [hja] using hdesc
  · intro hdesc
    exact ⟨a.right, rfl, hdesc⟩


/-- Away from the cut immediately after `a.left`, the adjacent transposition
preserves every initial segment. -/
theorem adjacentTransposition_le_iff
    (a : AdjacentPosition n) (p k : Fin n) (hp : p ≠ a.left) :
    adjacentTransposition a k ≤ p ↔ k ≤ p := by
  have hp_cases : p < a.left ∨ a.right ≤ p := by
    rcases lt_or_gt_of_ne hp with h | h
    · exact Or.inl h
    · right
      change a.left.1 + 1 ≤ p.1
      omega
  rcases hp_cases with hpbelow | hpabove
  · by_cases hleft : k = a.left
    · subst k
      simp [adjacentTransposition, Equiv.swap_apply_left,
        not_le_of_gt hpbelow,
        not_le_of_gt (hpbelow.trans a.left_lt_right)]
    · by_cases hright : k = a.right
      · subst k
        simp [adjacentTransposition, Equiv.swap_apply_right,
          not_le_of_gt hpbelow,
          not_le_of_gt (hpbelow.trans a.left_lt_right)]
      · simp [adjacentTransposition,
          Equiv.swap_apply_of_ne_of_ne hleft hright]
  · by_cases hleft : k = a.left
    · subst k
      simp [adjacentTransposition, Equiv.swap_apply_left,
        a.left_lt_right.le.trans hpabove, hpabove]
    · by_cases hright : k = a.right
      · subst k
        simp [adjacentTransposition, Equiv.swap_apply_right,
          a.left_lt_right.le.trans hpabove, hpabove]
      · simp [adjacentTransposition,
          Equiv.swap_apply_of_ne_of_ne hleft hright]


end FinPermutation

end Schubert
