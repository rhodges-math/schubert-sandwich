import SchubertSandwich.Permanents.ExactlyOnePairs
import Mathlib.Data.Fintype.Card

/-! # Consecutive addresses for the padded variable pairs

Variable fibres occupy consecutive blocks in variable order. The prefix of their padded sizes
and the within-fibre rank identify each existing pair by a unique bounded natural address.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical BigOperators

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- The total number of pairs in all padded variable fibres. -/
def variablePairCount (system : ClauseSystem variableCount clauseCount occurrenceCount) : ℕ :=
  ∑ var : Fin variableCount, max (fibreCount system.var var) 1

/-- The number of pairs in the fibres strictly before the selected variable. -/
def variablePairOffset (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (var : Fin variableCount) : ℕ :=
  ∑ other : Fin variableCount, if other < var then max (fibreCount system.var other) 1 else 0

/-- The within-fibre rank follows the sizes of all preceding fibres. -/
def variablePairIndex (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (pair : system.VariablePair) : ℕ := system.variablePairOffset pair.1 + pair.2.val

private theorem prefix_add_le {N : ℕ} (weight : Fin N → ℕ) (left right : Fin N)
    (h : left < right) :
    (∑ i : Fin N, if i < left then weight i else 0) + weight left ≤
      ∑ i : Fin N, if i < right then weight i else 0 := by
  let before := Finset.univ.filter (fun i : Fin N => i < left)
  let later := Finset.univ.filter (fun i : Fin N => i < right)
  have hnot : left ∉ before := by
    simp only [before, Finset.mem_filter, lt_self_iff_false, and_false, not_false_eq_true]
  have hsubset : insert left before ⊆ later := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp only [later, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp hi).2).trans h⟩
  calc
    _ = ∑ i ∈ insert left before, weight i := by
      rw [Finset.sum_insert hnot]
      simp only [before, Finset.sum_filter]
      omega
    _ ≤ ∑ i ∈ later, weight i := Finset.sum_le_sum_of_subset hsubset
    _ = _ := by simp only [later, Finset.sum_filter]

private theorem prefix_add_le_total {N : ℕ} (weight : Fin N → ℕ) (left : Fin N) :
    (∑ i : Fin N, if i < left then weight i else 0) + weight left ≤ ∑ i, weight i := by
  let before := Finset.univ.filter (fun i : Fin N => i < left)
  have hnot : left ∉ before := by
    simp only [before, Finset.mem_filter, lt_self_iff_false, and_false, not_false_eq_true]
  calc
    _ = ∑ i ∈ insert left before, weight i := by
      rw [Finset.sum_insert hnot]
      simp only [before, Finset.sum_filter]
      omega
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)), weight i :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The address lies in the total pair range. -/
theorem variablePairIndex_lt
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (pair : system.VariablePair) :
    system.variablePairIndex pair < system.variablePairCount := by
  have h := prefix_add_le_total (fun var => max (fibreCount system.var var) 1) pair.1
  have hlocal := pair.2.isLt
  dsimp only [variablePairIndex, variablePairCount, variablePairOffset]
  omega

/-- Pair addresses in a strictly earlier variable fibre are smaller. -/
theorem variablePairIndex_lt_of_var_lt
    (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (left right : system.VariablePair)
    (h : left.1 < right.1) : system.variablePairIndex left < system.variablePairIndex right := by
  have hprefix := prefix_add_le (fun var => max (fibreCount system.var var) 1) _ _ h
  have hlocal := left.2.isLt
  dsimp only [variablePairIndex, variablePairOffset]
  omega

/-- Equal pair addresses recover the variable label and its exact within-fibre rank. -/
theorem variablePairIndex_injective
    (system : ClauseSystem variableCount clauseCount occurrenceCount) :
    Function.Injective system.variablePairIndex := by
  intro left right h
  have hvar : left.1 = right.1 := by
    rcases lt_trichotomy left.1 right.1 with hlt | heq | hgt
    · exact False.elim ((ne_of_lt (variablePairIndex_lt_of_var_lt system left right hlt)) h)
    · exact heq
    · exact False.elim ((ne_of_lt (variablePairIndex_lt_of_var_lt system right left hgt)) h.symm)
  apply Sigma.ext hvar
  apply (Fin.heq_ext_iff (congrArg (fun var => max (fibreCount system.var var) 1) hvar)).mpr
  dsimp only [variablePairIndex] at h
  have hprefix := congrArg system.variablePairOffset hvar
  omega

/-- Consecutive pair addresses enumerate the entire padded variable-pair type. -/
def variablePairNumbering (system : ClauseSystem variableCount clauseCount occurrenceCount) :
    system.VariablePair ≃ Fin system.variablePairCount :=
  Equiv.ofBijective (fun pair => ⟨system.variablePairIndex pair, variablePairIndex_lt system pair⟩)
    ⟨fun _ _ h => variablePairIndex_injective system (congrArg Fin.val h), by
      by_contra h
      have hlt := Fintype.card_lt_of_injective_not_surjective
        (fun pair : system.VariablePair =>
          (⟨system.variablePairIndex pair, variablePairIndex_lt system pair⟩ :
            Fin system.variablePairCount))
        (fun _ _ heq => variablePairIndex_injective system (congrArg Fin.val heq)) h
      change Fintype.card (Σ var : Fin variableCount, Fin (max (fibreCount system.var var) 1)) <
        Fintype.card (Fin system.variablePairCount) at hlt
      rw [Fintype.card_fin] at hlt
      simp only [Fintype.card_sigma, Fintype.card_fin] at hlt
      exact (Nat.lt_irrefl system.variablePairCount) hlt⟩

/-- Numbering a pair returns exactly its prefix-plus-rank address. -/
theorem variablePairNumbering_val
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (pair : system.VariablePair) :
    (system.variablePairNumbering pair).val = system.variablePairIndex pair := rfl

end Permanents.ClauseSystem
