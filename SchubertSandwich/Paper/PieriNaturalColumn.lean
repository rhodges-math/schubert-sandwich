import SchubertSandwich.Paper.PieriNaturalCuts
import SchubertSandwich.Paper.PieriColumnSupport

/-! # Correctness of the executable separated-column product

The first active cut is the only column factor moving a position. Disjoint support identifies
the product there with that factor; a position outside all factors is fixed by the product.
-/

noncomputable section

namespace Sandwich

open Permanents Encodings LinearProgramming Schubert.FinPermutation
open scoped Classical

variable {m : ℕ} (a : AllocationIntervals m) (left right : ℕ → ℕ)
  (hleft : ∀ job : Fin (2 * m), left job.val = (a.left job).val)
  (hright : ∀ job : Fin (2 * m), right job.val = (a.right job).val)

include hleft hright

private theorem cut_read (index : Fin (m + 2 * m)) :
    pieriNaturalCut m left right index.val =
      (pieriCut a (finSumFinEquiv.symm index)).val := by
  simpa only [Equiv.apply_symm_apply] using
    pieriNaturalCut_eq a left right hleft hright (finSumFinEquiv.symm index)

/-- The natural column reader equals the product of the prescribed finite column factors. -/
theorem pieriNaturalColumn_eq (row : Fin (pieriRank m)) :
    pieriNaturalColumn m left right row.val = (pieriColumnPermutation a row).val := by
  let found := pieriNaturalFactorAt m left right row.val
  by_cases hfound : found < m + 2 * m
  · let index : Fin (m + 2 * m) := ⟨found, hfound⟩
    let cut := pieriCut a (finSumFinEquiv.symm index)
    have hcut : pieriNaturalCut m left right found = cut.val :=
      cut_read a left right hleft hright index
    have hactive : row.val + 1 = cut.val ∨ row.val = cut.val ∨ row.val = cut.val + 1 := by
      have h := firstIdx_spec (p := fun i =>
        row.val + 1 = pieriNaturalCut m left right i ∨
          row.val = pieriNaturalCut m left right i ∨
            row.val = pieriNaturalCut m left right i + 1) hfound
      change row.val + 1 = pieriNaturalCut m left right found ∨
        row.val = pieriNaturalCut m left right found ∨
          row.val = pieriNaturalCut m left right found + 1 at h
      simpa only [hcut] using h
    have hpos : 0 < cut.val := pieriCut_pos a _
    have hmove := (columnPieriFactor_support_iff cut hpos row).mpr hactive
    have hmem : columnPieriFactor cut ∈ (pieriCuts a).map columnPieriFactor := by
      apply List.mem_map.mpr
      refine ⟨cut, ?_, rfl⟩
      exact List.mem_ofFn.mpr ⟨index, rfl⟩
    have hproduct := Equiv.Perm.eq_on_support_mem_disjoint hmem
      (pieriColumnFactors_pairwise a) row hmove
    change pieriNaturalColumn m left right row.val = _
    rw [pieriNaturalColumn, show pieriNaturalFactorAt m left right row.val = found from rfl,
      ite_eq_left hfound, hcut]
    change _ = (((pieriCuts a).map columnPieriFactor).prod row).val
    rw [← hproduct, columnPieriFactor_apply_val cut hpos]
    split_ifs <;> omega
  · have hfixed : pieriColumnPermutation a row = row := by
      apply Equiv.Perm.notMem_support.mp
      intro hmove
      obtain ⟨factor, hfactor, hfactorMove⟩ :=
        Equiv.Perm.exists_mem_support_of_mem_support_prod hmove
      obtain ⟨cut, hcutMem, rfl⟩ := List.mem_map.mp hfactor
      obtain ⟨index, hindex⟩ := List.mem_ofFn.mp hcutMem
      subst cut
      have hactive := (columnPieriFactor_support_iff _ (pieriCut_pos a _) row).mp hfactorMove
      have hcut := cut_read a left right hleft hright index
      apply hfound
      apply firstIdx_lt_iff.mpr
      refine ⟨index.val, index.isLt, ?_⟩
      simpa only [hcut] using hactive
    rw [hfixed]
    exact ite_eq_right hfound

end Sandwich
