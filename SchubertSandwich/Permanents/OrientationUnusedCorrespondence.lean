import SchubertSandwich.Permanents.OrientationUnusedIndex
import SchubertSandwich.Permanents.OrientationWireFormulaRead

/-! # Recovering unused variables from the graph wire

Counting zero occurrence fibres agrees with the inherited finite variable order. The bounded
sum selector therefore recovers precisely the unused variable at each finite address.
-/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT
open scoped Classical

variable (n : ℕ) (formula : CNF) (segments : ℕ) (hvars : CNFInWidth n formula)

/-- The natural unused-variable count equals the finite unused-variable subtype cardinality. -/
theorem orientationWireUnused_code :
    orientationWireUnused (pair (boundedCNFCode n formula) (List.replicate segments true)) =
      Nat.card (cnfClauseSystem n formula hvars).UnusedVariable := by
  rw [orientationWireUnused, orientationWireUnusedRank, orientationWireVariables_code,
    card_filter_range_fin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro var _
  rw [orientationWireVarCount_code n formula segments hvars var]

/-- The raw prefix rank is the increasing finite unused-variable address. -/
theorem orientationWireUnusedRank_code
    (var : (cnfClauseSystem n formula hvars).UnusedVariable) :
    orientationWireUnusedRank
        (pair (boundedCNFCode n formula) (List.replicate segments true)) var.val.val =
      ((cnfClauseSystem n formula hvars).unusedVariableNumbering var).val := by
  let wire := pair (boundedCNFCode n formula) (List.replicate segments true)
  have hbound : (Finset.range var.val.val).filter (fun j => orientationWireVarCount wire j = 0) =
      (Finset.range n).filter (fun j => j < var.val.val ∧ orientationWireVarCount wire j = 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have hv := var.val.isLt
    omega
  rw [orientationWireUnusedRank, hbound, card_filter_range_fin,
    ClauseSystem.unusedVariableNumbering_val]
  congr 1
  apply Finset.filter_congr
  intro other _
  rw [orientationWireVarCount_code n formula segments hvars other]
  rfl

/-- The bounded sum reader returns the original unused variable at its finite address. -/
theorem orientationWireUnusedVar_code
    (var : (cnfClauseSystem n formula hvars).UnusedVariable) :
    orientationWireUnusedVar
        (pair (boundedCNFCode n formula) (List.replicate segments true))
        ((cnfClauseSystem n formula hvars).unusedVariableNumbering var).val = var.val.val := by
  let wire := pair (boundedCNFCode n formula) (List.replicate segments true)
  have hzero : orientationWireVarCount wire var.val.val = 0 := by
    rw [orientationWireVarCount_code n formula segments hvars var.val]
    exact var.property
  have hrank := orientationWireUnusedRank_code n formula segments hvars var
  unfold orientationWireUnusedVar
  rw [orientationWireVariables_code, Finset.sum_eq_single var.val.val]
  · exact ite_eq_left ⟨hzero, hrank⟩
  · intro other hother hne
    apply ite_eq_right
    rintro ⟨hzeroOther, hrankOther⟩
    have hlt : other < n := Finset.mem_range.mp hother
    have hfibre : fibreCount (cnfClauseSystem n formula hvars).var ⟨other, hlt⟩ = 0 := by
      rw [← orientationWireVarCount_code n formula segments hvars ⟨other, hlt⟩]
      exact hzeroOther
    let u : (cnfClauseSystem n formula hvars).UnusedVariable := ⟨⟨other, hlt⟩, hfibre⟩
    have huRank := orientationWireUnusedRank_code n formula segments hvars u
    have hnum : (cnfClauseSystem n formula hvars).unusedVariableNumbering u =
        (cnfClauseSystem n formula hvars).unusedVariableNumbering var :=
      Fin.ext (huRank.symm.trans hrankOther)
    have hu := (cnfClauseSystem n formula hvars).unusedVariableNumbering.injective hnum
    exact hne (congrArg (fun u : (cnfClauseSystem n formula hvars).UnusedVariable => u.val.val) hu)
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr var.val.isLt))

end Permanents
