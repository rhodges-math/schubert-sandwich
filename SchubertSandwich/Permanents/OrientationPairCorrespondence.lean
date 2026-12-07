import SchubertSandwich.Permanents.OrientationFibreCorrespondence
import SchubertSandwich.Permanents.OrientationWireFormulaRead

/-! # Decoding finite padded variable-pair addresses

The sum selector has exactly one containing variable block. On a canonical formula wire its
prefixes equal the finite offsets, so the variable and within-fibre rank are recovered exactly.
-/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT
open scoped Classical BigOperators

/-- A containing padded interval determines the variable selected by the raw sum reader. -/
theorem orientationWirePairVar_of_interval (wire : List Bool) (var ordinal : ℕ)
    (hvar : var < orientationWireVariables wire)
    (hinterval : orientationWirePairOffset wire var ≤ ordinal ∧
      ordinal < orientationWirePairOffset wire (var + 1)) :
    orientationWirePairVar wire ordinal = var := by
  unfold orientationWirePairVar
  rw [Finset.sum_eq_single var]
  · exact ite_eq_left hinterval
  · intro other _ hne
    apply ite_eq_right
    intro hother
    exact hne (paddedFibrePrefix_interval_unique
      (orientationWireOccurrences wire) (orientationWireVar wire) hother hinterval)
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr hvar))

variable (n : ℕ) (formula : CNF) (segments : ℕ) (hvars : CNFInWidth n formula)

/-- A raw variable offset is exactly the finite prefix of padded fibre sizes. -/
theorem orientationWirePairOffset_code (var : Fin n) :
    orientationWirePairOffset
        (pair (boundedCNFCode n formula) (List.replicate segments true)) var.val =
      (cnfClauseSystem n formula hvars).variablePairOffset var := by
  rw [orientationWirePairOffset, orientationWireOccurrences_code]
  have h := paddedFibrePrefix_eq_finite (cnfClauseSystem n formula hvars).var
    (orientationWireVar (pair (boundedCNFCode n formula) (List.replicate segments true)))
    (orientationWireVar_code n formula segments hvars) var.val var.isLt.le
  simpa only [ClauseSystem.variablePairOffset, Fin.lt_def] using h

/-- The raw total pair range is the same sum as the finite sigma type. -/
theorem orientationWirePairs_code :
    orientationWirePairs (pair (boundedCNFCode n formula) (List.replicate segments true)) =
      (cnfClauseSystem n formula hvars).variablePairCount := by
  rw [orientationWirePairs, orientationWireVariables_code,
    orientationWirePairOffset, orientationWireOccurrences_code]
  have h := paddedFibrePrefix_eq_finite (cnfClauseSystem n formula hvars).var
    (orientationWireVar (pair (boundedCNFCode n formula) (List.replicate segments true)))
    (orientationWireVar_code n formula segments hvars) n (le_refl n)
  simpa only [ClauseSystem.variablePairCount, Fin.is_lt, ite_true] using h

/-- Each finite pair address lies inside the raw interval of its own variable. -/
theorem orientationWirePairIndex_interval (pair : (cnfClauseSystem n formula hvars).VariablePair) :
    let wire := Complexity.pair (boundedCNFCode n formula) (List.replicate segments true)
    orientationWirePairOffset wire pair.1.val ≤
        (cnfClauseSystem n formula hvars).variablePairIndex pair ∧
      (cnfClauseSystem n formula hvars).variablePairIndex pair <
        orientationWirePairOffset wire (pair.1.val + 1) := by
  dsimp only
  have hnext : ∀ wire var,
      orientationWirePairOffset wire (var + 1) = orientationWirePairOffset wire var +
        max (orientationWireVarCount wire var) 1 := by
    intro wire var
    simp only [orientationWirePairOffset, paddedFibrePrefix, Finset.sum_range_succ,
      orientationWireVarCount]
  rw [hnext, orientationWirePairOffset_code n formula segments hvars pair.1,
    orientationWireVarCount_code n formula segments hvars pair.1]
  have hlocal := pair.2.isLt
  dsimp only [ClauseSystem.variablePairIndex]
  omega

/-- The selected variable is exactly the variable of the encoded finite pair. -/
theorem orientationWirePairVar_code (pair : (cnfClauseSystem n formula hvars).VariablePair) :
    orientationWirePairVar
        (Complexity.pair (boundedCNFCode n formula) (List.replicate segments true))
        ((cnfClauseSystem n formula hvars).variablePairIndex pair) = pair.1.val := by
  apply orientationWirePairVar_of_interval
  · rw [orientationWireVariables_code]
    exact pair.1.isLt
  · exact orientationWirePairIndex_interval n formula segments hvars pair

/-- Subtracting the recovered variable offset gives the original within-fibre rank. -/
theorem orientationWirePairRank_code (pair : (cnfClauseSystem n formula hvars).VariablePair) :
    orientationWirePairRank
        (Complexity.pair (boundedCNFCode n formula) (List.replicate segments true))
        ((cnfClauseSystem n formula hvars).variablePairIndex pair) = pair.2.val := by
  rw [orientationWirePairRank, orientationWirePairVar_code n formula segments hvars pair,
    orientationWirePairOffset_code n formula segments hvars pair.1]
  simp only [ClauseSystem.variablePairIndex, Nat.add_sub_cancel_left]

/-- The raw cyclic successor agrees with the sole finite variable-pair cycle. -/
theorem orientationWireNextPair_code (pair : (cnfClauseSystem n formula hvars).VariablePair) :
    orientationWireNextPair
        (Complexity.pair (boundedCNFCode n formula) (List.replicate segments true))
        ((cnfClauseSystem n formula hvars).variablePairIndex pair) =
      (cnfClauseSystem n formula hvars).variablePairIndex
        ((cnfClauseSystem n formula hvars).nextVariablePair pair) := by
  simp only [orientationWireNextPair, orientationWirePairVar_code n formula segments hvars pair,
    orientationWirePairRank_code n formula segments hvars pair,
    orientationWirePairOffset_code n formula segments hvars pair.1,
    orientationWireVarCount_code n formula segments hvars pair.1]
  rfl

/-- Occurrence incidence addresses use their original finite increasing fibre ranks. -/
theorem orientationWireOccPair_code (j : Fin formula.flatten.length) :
    orientationWireOccPair
        (pair (boundedCNFCode n formula) (List.replicate segments true)) j.val =
      (cnfClauseSystem n formula hvars).variablePairIndex
        ((cnfClauseSystem n formula hvars).occurrencePair j) := by
  rw [orientationWireOccPair, orientationWireVar_code n formula segments hvars,
    orientationWirePairOffset_code n formula segments hvars
      ((cnfClauseSystem n formula hvars).var j),
    orientationWireFibreRank_code n formula segments hvars]
  rw [ClauseSystem.variablePairIndex, ClauseSystem.occurrencePair_rank]
  rfl

end Permanents
