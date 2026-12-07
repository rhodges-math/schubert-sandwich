import SchubertSandwich.Paper.PieriAllocationEquiv
import SchubertSandwich.SchubertIntersections.PolynomialCoefficients
import SchubertSandwich.SchubertPolynomials.Products.SeparatedColumns

/-! # The allocation count as a Schubert coefficient

The separated column rule counts endpoint sequences once. The allocation bijection identifies
those sequences with the original unordered two-job allocations.
-/

noncomputable section

namespace Sandwich

open Permanents Schubert.FinPermutation SchubertIntersections
open scoped Classical

/-- The two-box rule gives the generic coefficient of an admissible endpoint exactly once. -/
theorem schubertCoefficient_columnPieri {n : ℕ} (cut : Fin (n - 1))
    (hpos : 0 < cut.val) (u w : Equiv.Perm (Fin n)) :
    schubertCoefficient u (columnPieriFactor cut) w =
      if ColumnPieriStep cut u w then 1 else 0 := by
  apply Int.ofNat_inj.mp
  rw [schubertCoefficient_eq_structureConst, SchubertPolynomial.structureConst_column cut hpos]
  split_ifs <;> rfl

private theorem pieriCuts_spaced {m : ℕ} (a : AllocationIntervals m) :
    (∀ cut ∈ pieriCuts a, 0 < cut.val) ∧
      (pieriCuts a).Pairwise (fun left right => left.val + 3 ≤ right.val) := by
  constructor
  ·
    intro cut hcut
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hcut
    exact pieriCut_pos a _
  ·
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact pieriCuts_separated a (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
      (by simpa only [Equiv.apply_symm_apply] using hij)

/-- The prescribed separated-column Schubert coefficient is exactly the allocation count. -/
theorem pieriCoefficient_eq_count {m : ℕ} (a : AllocationIntervals m) (hm : 0 < m) :
    schubertCoefficient (pieriInitial a) (pieriColumnPermutation a) (pieriTarget a) = a.count := by
  obtain ⟨hpos, hsep⟩ := pieriCuts_spaced a
  have h := SchubertPolynomial.structureConst_separated_columns (pieriCuts a) hpos hsep
    (pieriInitial a) (pieriTarget a)
  have hc := pieriSequence_card_eq_allocations a hm
  rw [Nat.card_eq_fintype_card] at hc
  rw [hc] at h
  apply Int.ofNat_inj.mp
  rw [schubertCoefficient_eq_structureConst]
  exact h

/-- Every constructed triple is balanced, including when there are no allocations. -/
theorem pieriCoefficient_balanced {m : ℕ} (a : AllocationIntervals m) :
    length (pieriTarget a) = length (pieriInitial a) + length (pieriColumnPermutation a) := by
  obtain ⟨hpos, hsep⟩ := pieriCuts_spaced a
  have h := SchubertPolynomial.length_spacedCutProduct (r := 2) (Or.inr rfl) (pieriCuts a)
    (fun k hk => by have := hpos k hk; omega) hsep
  change length (pieriColumnPermutation a) = 2 * (pieriCuts a).length at h
  rw [pieriTarget_length, h, pieriCuts_length]
  omega

end Sandwich
