import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddressSyntax
import SchubertSandwich.PolynomialSystems.DecoderEncoding.FiniteSignAlternatives

/-! # Write the polynomial-size Boolean syntax separately from the literal suffix -/

namespace PolynomialSystems

local notation "formulaCode" => PolynomialSystems.formulaWord
local notation "bitsOf" => PolynomialSystems.fixedNatBits

/-- The fixed-width tag and atom-index fields at one syntax node. -/
def qeNodeWord (atoms tag value : ℕ) : List Bool :=
  bitsOf 3 tag ++ bitsOf (atoms.log2 + 1) value

/-- A conjunction is a sequence of connective and atom nodes ending in true. -/
theorem qeFormulaWord_conjoin {atoms : ℕ} (indices : List (Fin atoms)) :
    formulaCode (SignFormula.conjoin indices) =
      indices.flatMap (fun i => qeNodeWord atoms 4 0 ++ qeNodeWord atoms 2 i.val) ++ qeNodeWord
        atoms 1 0 := by
  induction indices with
  | nil => exact qeFormulaWord_truth true
  | cons i indices ih =>
    simp only [SignFormula.conjoin, qeFormulaWord_conj, qeFormulaWord_atom, ih, List.flatMap_cons,
      qeNodeWord, List.append_assoc]

/-- The disjunction writes each entire alternative, followed by the false terminator. -/
theorem qeFormulaWord_chooseSigns {atoms : ℕ} (clauses : List (List (Fin atoms))) :
    formulaCode (SignFormula.chooseSigns clauses) =
      clauses.flatMap (fun clause => qeNodeWord atoms 5 0 ++ formulaCode (.conjoin clause)) ++
        qeNodeWord atoms 0 0 := by
  induction clauses with
  | nil => exact qeFormulaWord_truth false
  | cons first rest ih =>
    simp only [SignFormula.chooseSigns, qeFormulaWord_disj, ih, List.flatMap_cons, qeNodeWord,
      List.append_assoc]

end PolynomialSystems

