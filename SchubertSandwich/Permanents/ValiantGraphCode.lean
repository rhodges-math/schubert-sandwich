import SchubertSandwich.Permanents.ValiantBaseEntries
import SchubertSandwich.Permanents.ValiantSubdivisions
import SchubertSandwich.Permanents.ValiantSystems
import SchubertSandwich.Permanents.ValiantFormulaFields
import SchubertSandwich.Permanents.SignedPermanentEncoding

/-!
# The signed matrix of a finite CNF stream

The original cycle vertices are followed by two private subdivision vertices per occurrence.
Four XOR vertices per occurrence complete a graph whose permanent counts satisfying assignments.
-/

namespace Permanents

/-- The original cycle vertices comprise both dummy blocks and two occurrence copies. -/
def valiantBaseVertexCount (variableCount : ℕ) (code : List Bool) : ℕ :=
  variableCount + cnfClauseCount code + 2 * cnfLiteralCount code

/-- The signed matrix order includes the private vertices and all four-vertex XOR attachments. -/
def valiantOrder (variableCount : ℕ) (code : List Bool) : ℕ :=
  valiantBaseVertexCount variableCount code + 2 * cnfLiteralCount code + 4 * cnfLiteralCount code

/-- The uniform signed matrix obtained from the natural clause-incidence readers. -/
def valiantMatrix (variableCount : ℕ) (code : List Bool) :
    Matrix (Fin (valiantOrder variableCount code)) (Fin (valiantOrder variableCount code)) ℤ :=
  let C := cnfClauseCount code
  let M := cnfLiteralCount code
  let V := valiantBaseVertexCount variableCount code
  let var := cnfLiteralVariable code
  let clause := cnfLiteralClause code
  let sign := cnfLiteralSign code
  xorSystemMatrix (V + 2 * M) M
    (subdivisionEntry V M (clauseBaseEntry variableCount C M var clause sign)
      (clauseTarget variableCount C M var sign))
    (clauseSource variableCount C M) (fun k p => V + 2 * k + p)

/-- The signed-magnitude matrix code has two magnitude bits per entry. -/
def valiantGraphCode (variableCount : ℕ) (code : List Bool) : List Bool :=
  signedMatrixCode (valiantOrder variableCount code) 2 (valiantMatrix variableCount code)

/-- Four vertex blocks and six auxiliary vertices per occurrence give the total size. -/
theorem valiantOrder_eq (variableCount : ℕ) (code : List Bool) :
    valiantOrder variableCount code = variableCount + cnfClauseCount code + 8 * cnfLiteralCount
      code := by
  simp only [valiantOrder, valiantBaseVertexCount]
  omega

/-- The complete signed matrix uses no entry of magnitude greater than two. -/
theorem valiantMatrix_abs_le (variableCount : ℕ) (code : List Bool)
    (row column : Fin (valiantOrder variableCount code)) :
    |valiantMatrix variableCount code row column| ≤ 2 := by
  unfold valiantMatrix
  dsimp only [xorSystemMatrix]
  apply xorSystemEntry_abs_le _ _ _ _ _ 2 (by decide)
  intro i _ j _
  exact subdivisionEntry_abs_le _ _ _ _ 2 (by decide)
    (fun r c => clauseBaseEntry_abs_le _ _ _ _ _ _ r c) i j

/-- Two magnitude bits suffice for every entry of the graph matrix. -/
theorem valiantMatrix_natAbs_lt (variableCount : ℕ) (code : List Bool)
    (row column : Fin (valiantOrder variableCount code)) :
    (valiantMatrix variableCount code row column).natAbs < 2 ^ 2 := by
  have hcast : ((valiantMatrix variableCount code row column).natAbs : ℤ) ≤ 2 := by
    simpa only [Int.natCast_natAbs] using valiantMatrix_abs_le variableCount code row column
  have hnat : (valiantMatrix variableCount code row column).natAbs ≤ 2 := by
    exact_mod_cast hcast
  exact hnat.trans_lt (by decide)

end Permanents
