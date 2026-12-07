import SchubertSandwich.FlagVarieties.TypeA.Polynomials.AdjacentRoots

/-! # Commutation at separated adjacent positions

Disjoint adjacent supports give commuting transpositions and variable
swaps. Applying the alternating-quotient identities then proves distant
commutation for the integral divided-difference operators.
-/

namespace Schubert

noncomputable section

open FinPermutation

variable {n : ℕ}

/-- Two adjacent positions are separated when their two-element supports are
disjoint.  For adjacent intervals this is equivalent to a gap in one of the
two possible orders. -/
def SeparatedAdjacentPositions (a b : AdjacentPosition n) : Prop :=
  a.right < b.left ∨ b.right < a.left

/-- All endpoints belonging to two separated adjacent positions are distinct. -/
theorem separated_endpoint_ne
    (a b : AdjacentPosition n) (h : SeparatedAdjacentPositions a b) :
    a.left ≠ b.left ∧ a.left ≠ b.right ∧
      a.right ≠ b.left ∧ a.right ≠ b.right := by
  rcases h with h | h
  · exact ⟨(a.left_lt_right.trans h).ne,
      (a.left_lt_right.trans (h.trans b.left_lt_right)).ne,
      h.ne, (h.trans b.left_lt_right).ne⟩
  · exact ⟨(b.left_lt_right.trans h).ne.symm,
      h.ne.symm,
      (b.left_lt_right.trans (h.trans a.left_lt_right)).ne.symm,
      (h.trans a.left_lt_right).ne.symm⟩

/-- Disjoint adjacent transpositions commute as permutations. -/
theorem adjacentTransposition_commute
    (a b : AdjacentPosition n) (h : SeparatedAdjacentPositions a b) :
    (adjacentTransposition a : Fin n → Fin n) ∘ adjacentTransposition b =
      (adjacentTransposition b : Fin n → Fin n) ∘ adjacentTransposition a := by
  obtain ⟨halbl, halbr, harbl, harbr⟩ :=
    separated_endpoint_ne a b h
  funext k
  by_cases hkal : k = a.left
  · subst k
    simp [adjacentTransposition, Equiv.swap_apply_def, halbl, halbr, harbl, harbr]
  · by_cases hkar : k = a.right
    · subst k
      simp [adjacentTransposition, Equiv.swap_apply_def, halbl, halbr, harbl, harbr]
    · by_cases hkbl : k = b.left
      · subst k
        simp [adjacentTransposition, Equiv.swap_apply_def,
          halbl.symm, halbr.symm, harbl.symm, harbr.symm]
      · by_cases hkbr : k = b.right
        · subst k
          simp [adjacentTransposition, Equiv.swap_apply_def,
            halbl.symm, halbr.symm, harbl.symm, harbr.symm]
        · simp [adjacentTransposition,
            Equiv.swap_apply_def, hkal, hkar, hkbl, hkbr]

/-- Variable swaps at separated adjacent positions commute. -/
theorem adjacentVariableSwap_commute
    (a b : AdjacentPosition n) (h : SeparatedAdjacentPositions a b)
    (p : BorelPresentation.PolynomialRing n) :
    adjacentVariableSwap a (adjacentVariableSwap b p) =
      adjacentVariableSwap b (adjacentVariableSwap a p) := by
  simp only [adjacentVariableSwap, MvPolynomial.renameEquiv_apply]
  simp_rw [MvPolynomial.rename_rename]
  congr 2
  exact adjacentTransposition_commute a b h

private theorem swap_root_of_separated
    (a b : AdjacentPosition n) (h : SeparatedAdjacentPositions a b) :
    adjacentVariableSwap a (adjacentRootPolynomial b) =
      adjacentRootPolynomial b := by
  obtain ⟨halbl, halbr, harbl, harbr⟩ :=
    separated_endpoint_ne a b h
  rw [adjacentRootPolynomial, map_sub]
  rw [adjacentVariableSwap_X_other a b.left halbl.symm harbl.symm,
    adjacentVariableSwap_X_other a b.right halbr.symm harbr.symm]

/-- Type-A distant-commutation relation for the integral divided-difference
operators. -/
theorem adjacentDividedDifference_commute
    (a b : AdjacentPosition n) (h : SeparatedAdjacentPositions a b)
    (p : BorelPresentation.PolynomialRing n) :
    adjacentDividedDifference a (adjacentDividedDifference b p) =
      adjacentDividedDifference b (adjacentDividedDifference a p) := by
  apply mul_left_cancel₀
    (mul_ne_zero (adjacentRootPolynomial_ne_zero a)
      (adjacentRootPolynomial_ne_zero b))
  have hrootA (q : BorelPresentation.PolynomialRing n) :
      adjacentRootPolynomial a * adjacentDividedDifference a q =
        q - adjacentVariableSwap a q :=
    adjacentDividedDifference.root_mul a q
  have hrootB (q : BorelPresentation.PolynomialRing n) :
      adjacentRootPolynomial b * adjacentDividedDifference b q =
        q - adjacentVariableSwap b q :=
    adjacentDividedDifference.root_mul b q
  calc
    (adjacentRootPolynomial a * adjacentRootPolynomial b) *
        adjacentDividedDifference a (adjacentDividedDifference b p) =
      adjacentRootPolynomial b *
        (adjacentRootPolynomial a *
          adjacentDividedDifference a (adjacentDividedDifference b p)) := by
            ring
    _ = adjacentRootPolynomial b *
        (adjacentDividedDifference b p -
          adjacentVariableSwap a (adjacentDividedDifference b p)) := by
            rw [hrootA]
    _ = adjacentRootPolynomial b * adjacentDividedDifference b p -
        adjacentVariableSwap a
          (adjacentRootPolynomial b * adjacentDividedDifference b p) := by
      rw [map_mul, swap_root_of_separated a b h]
      ring
    _ = (p - adjacentVariableSwap b p) -
        adjacentVariableSwap a (p - adjacentVariableSwap b p) := by
      rw [hrootB p]
    _ = p - adjacentVariableSwap a p - adjacentVariableSwap b p +
        adjacentVariableSwap a (adjacentVariableSwap b p) := by
      rw [map_sub]
      ring
    _ = p - adjacentVariableSwap b p - adjacentVariableSwap a p +
        adjacentVariableSwap b (adjacentVariableSwap a p) := by
      rw [adjacentVariableSwap_commute a b h p]
      ring
    _ = adjacentRootPolynomial a * adjacentDividedDifference a p -
        adjacentVariableSwap b
          (adjacentRootPolynomial a * adjacentDividedDifference a p) := by
      rw [hrootA p]
      rw [map_sub]
      ring
    _ = adjacentRootPolynomial a *
        (adjacentDividedDifference a p -
          adjacentVariableSwap b (adjacentDividedDifference a p)) := by
      rw [map_mul,
        swap_root_of_separated b a (h.elim Or.inr Or.inl)]
      ring
    _ = (adjacentRootPolynomial a * adjacentRootPolynomial b) *
        adjacentDividedDifference b (adjacentDividedDifference a p) := by
      rw [← hrootB]
      ring

end

end Schubert
