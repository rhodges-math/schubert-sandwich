import SchubertSandwich.PolynomialSystems.RenegarEncoding
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padding.Resource

/-! # The encoded real quantifier-elimination shape has compact length -/

namespace PolynomialSystems

private def shapeField (n : ℕ) : List Bool :=
  let width := n.log2 + 1
  List.replicate width true ++ false :: List.ofFn (fun i : Fin width => n.testBit i.val)

private def shapeBlock (block : RealQuantifier × ℕ) : List Bool :=
  (match block.1 with | .exists' => false | .forall' => true) :: shapeField block.2

private theorem shapeField_length (n : ℕ) :
    (shapeField n).length = 2 * n.log2 + 3 := by
  simp only [shapeField, List.length_append, List.length_replicate, List.length_cons,
    List.length_ofFn]
  omega

private theorem shapeField_linear (n : ℕ) : (shapeField n).length ≤ 2 * n + 3 := by
  rw [shapeField_length]
  have h := Nat.log2_le_self n
  omega

private theorem shapeField_coefficient (n : ℕ) :
    (shapeField n).length ≤ 2 * (n + 2).size + 1 := by
  rw [shapeField_length]
  have large : n + 2 < 2 ^ (n + 2).size := Nat.size_le.mp le_rfl
  have width : n.log2 < (n + 2).size := by
    by_cases zero : n = 0
    · subst n
      decide
    · exact (Nat.log2_lt zero).mpr (by omega)
  omega

private theorem shapeBlock_family_length (blocks : List (RealQuantifier × ℕ)) :
    (blocks.flatMap shapeBlock).length ≤ 2 * quantifiedVariableCount blocks + 4 *
      blocks.length := by
  induction blocks with
  | nil => simp [quantifiedVariableCount]
  | cons block rest ih =>
    have bound := shapeField_linear block.2
    simp only [List.flatMap_cons, List.length_append, shapeBlock, List.length_cons,
      quantifiedVariableCount]
    omega

/-- The shape word keeps block tags even when a quantifier block has zero width. -/
theorem realQEShape_wire_length (shape : RealQEShape) :
    shape.wire.length ≤
      2 * shape.geometrySize + 2 * (shape.coefficientWidth + 2).size + 6 * shape.blocks.length
        + 16 := by
  change (shapeField shape.blocks.length ++ shape.blocks.flatMap shapeBlock ++
    shapeField shape.atomCount ++ shapeField shape.degreeBound ++ shapeField shape.coefficientWidth
      ++
    shapeField shape.formulaSize).length ≤ _
  simp only [List.length_append, RealQEShape.geometrySize]
  have blocks := shapeBlock_family_length shape.blocks
  have blockLength := shapeField_linear shape.blocks.length
  have atoms := shapeField_linear shape.atomCount
  have degree := shapeField_linear shape.degreeBound
  have syntaxLength := shapeField_linear shape.formulaSize
  have coefficients := shapeField_coefficient shape.coefficientWidth
  omega

/-- For a fixed block bound the shape word is linear in Renegar's resource parameter. -/
theorem realQEFormula_shape_length (formula : RealQEFormula) (degree width blockBound : ℕ)
    (blocks : formula.blocks.length ≤ blockBound) :
    (formula.shape degree width).wire.length ≤
      (6 * blockBound + 20) * (formula.geometrySize degree + (width + 2).size + 2) := by
  have base := realQEShape_wire_length (formula.shape degree width)
  change (formula.shape degree width).wire.length ≤
    2 * formula.geometrySize degree + 2 * (width + 2).size + 6 * formula.blocks.length + 16 at base
  have cover : 6 * blockBound + 18 ≤ (6 * blockBound + 18) *
      (formula.geometrySize degree + (width + 2).size + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  rw [show 6 * blockBound + 20 = (6 * blockBound + 18) + 2 by omega, Nat.add_mul]
  omega

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems

end RelativizedClasses
