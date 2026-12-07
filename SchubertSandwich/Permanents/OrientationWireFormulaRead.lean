import SchubertSandwich.Permanents.OrientationGraphWire
import SchubertSandwich.Permanents.ExactlyOneCNFCode

/-! # Formula fields in the orientation graph wire

The bounded clause code and unary path length recover the finite clause-system parameters.
The occurrence readers agree with the same finite variable, clause and sign functions.
-/

namespace Permanents

open Complexity Complexity.SAT

variable (n : ℕ) (formula : CNF) (segments : ℕ)

/-- The graph wire contains the original canonical clause stream. -/
theorem orientationWireFormula_code :
    orientationWireFormula (pair (boundedCNFCode n formula) (List.replicate segments true)) =
      formula.encode := by
  simp only [orientationWireFormula, boundedCNFCode, pairFst_pair, pairSnd_pair]

/-- The unary path-length field is read exactly. -/
theorem orientationWireSegments_code :
    orientationWireSegments (pair (boundedCNFCode n formula) (List.replicate segments true)) =
      segments := by
  simp only [orientationWireSegments, pairSnd_pair, List.length_replicate]

/-- The declared variables include those not occurring in the clause stream. -/
theorem orientationWireVariables_code :
    orientationWireVariables (pair (boundedCNFCode n formula) (List.replicate segments true)) =
      n := by
  simp only [orientationWireVariables, boundedCNFCode, pairFst_pair, List.length_replicate]

/-- Every clause terminator is counted once. -/
theorem orientationWireClauses_code :
    orientationWireClauses (pair (boundedCNFCode n formula) (List.replicate segments true)) =
      formula.length := by
  rw [orientationWireClauses, orientationWireFormula_code, cnfClauseCount_encode]

/-- Every repeated literal occurrence has its own counted stream position. -/
theorem orientationWireOccurrences_code :
    orientationWireOccurrences (pair (boundedCNFCode n formula) (List.replicate segments true)) =
      formula.flatten.length := by
  rw [orientationWireOccurrences, orientationWireFormula_code, cnfLiteralCount_encode]

/-- The variable reader is the variable field of the sole finite clause system. -/
theorem orientationWireVar_code (hvars : CNFInWidth n formula) (j : Fin formula.flatten.length) :
    orientationWireVar (pair (boundedCNFCode n formula) (List.replicate segments true)) j.val =
      ((cnfClauseSystem n formula hvars).var j).val := by
  rw [orientationWireVar, orientationWireFormula_code]
  rfl

/-- The clause reader is the clause field of the sole finite clause system. -/
theorem orientationWireClause_code (hvars : CNFInWidth n formula)
    (j : Fin formula.flatten.length) :
    orientationWireClause (pair (boundedCNFCode n formula) (List.replicate segments true)) j.val =
      ((cnfClauseSystem n formula hvars).clause j).val := by
  rw [orientationWireClause, orientationWireFormula_code]
  rfl

/-- The sign reader is the sign field of the sole finite clause system. -/
theorem orientationWireSign_code (hvars : CNFInWidth n formula) (j : Fin formula.flatten.length) :
    orientationWireSign (pair (boundedCNFCode n formula) (List.replicate segments true)) j.val =
      (cnfClauseSystem n formula hvars).sign j := by
  rw [orientationWireSign, orientationWireFormula_code]
  rfl

/-- The variable occurrence count agrees with its finite fibre cardinality. -/
theorem orientationWireVarCount_code (hvars : CNFInWidth n formula) (v : Fin n) :
    orientationWireVarCount (pair (boundedCNFCode n formula) (List.replicate segments true)) v.val =
      fibreCount (cnfClauseSystem n formula hvars).var v := by
  rw [orientationWireVarCount, orientationWireOccurrences_code]
  exact rawFibreCount_eq_fibreCount _ _ (orientationWireVar_code n formula segments hvars) v

/-- The constraint arity agrees with its finite clause fibre cardinality. -/
theorem orientationWireClauseCount_code (hvars : CNFInWidth n formula) (c : Fin formula.length) :
    orientationWireClauseCount
        (pair (boundedCNFCode n formula) (List.replicate segments true)) c.val =
      fibreCount (cnfClauseSystem n formula hvars).clause c := by
  rw [orientationWireClauseCount, orientationWireOccurrences_code]
  exact rawFibreCount_eq_fibreCount _ _ (orientationWireClause_code n formula segments hvars) c

/-- The occurrence rank agrees with the finite increasing rank inside its variable fibre. -/
theorem orientationWireFibreRank_code (hvars : CNFInWidth n formula)
    (j : Fin formula.flatten.length) :
    orientationWireFibreRank
      (pair (boundedCNFCode n formula) (List.replicate segments true)) j.val =
      fibreRank (cnfClauseSystem n formula hvars).var j := by
  exact rawFibreCount_eq_fibreRank _ _ (orientationWireVar_code n formula segments hvars) j

end Permanents
