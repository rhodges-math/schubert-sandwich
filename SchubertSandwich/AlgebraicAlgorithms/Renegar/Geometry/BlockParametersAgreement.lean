import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.BlockParametersBounds
import SchubertSandwich.RealAlgebraicSets.Elimination.OutputFromFreeState
import SchubertSandwich.PolynomialSystems.Elimination.InputCoefficientMagnitude

/-! # Static descriptions of the block projection states -/

namespace PolynomialSystems

open MvPolynomial WithinExponent

/-- The numeric state gives the exact test count and certified coefficient caps. -/
structure RenegarBlockParameters.Describes (p : RenegarBlockParameters)
    {blocks : List RealBlock} (S : BlockState blocks) : Prop where
  tests_eq : p.tests = S.tests
  degree_le : ∀ i, (S.polynomial i).totalDegree ≤ p.degree
  weight : S.FitsWeight p.weight

namespace RenegarBlockParameters

end RenegarBlockParameters

/-- The untouched quantified prefix after the specified number of projections. -/
def renegarRemainingBlocks (shape : RealQEShape) (stage : ℕ) : List RealBlock :=
  shape.blocks.take (shape.blocks.length - stage)

/-- The individual block selected for an active stage. -/
def renegarBlockFromRight (shape : RealQEShape) (stage : ℕ)
    (active : stage < shape.blocks.length) : RealBlock :=
  shape.blocks[shape.blocks.length - (stage + 1)]'(by omega)

/-- An active stage splits the remaining prefix into its retained blocks and its last block. -/
theorem renegarRemainingBlocks_snoc (shape : RealQEShape) {stage : ℕ}
    (active : stage < shape.blocks.length) :
    renegarRemainingBlocks shape stage =
      renegarRemainingBlocks shape (stage + 1) ++ [renegarBlockFromRight shape stage active] := by
  unfold renegarRemainingBlocks renegarBlockFromRight
  have length : shape.blocks.length - stage = shape.blocks.length - (stage + 1) + 1 := by omega
  rw [length, List.take_add_one, List.getElem?_eq_getElem (by omega)]
  rfl

/-- At an active stage the shape's width is the number of variables in the selected block. -/
theorem renegarBlockWidthFromRight_eq (shape : RealQEShape) {stage : ℕ}
    (active : stage < shape.blocks.length) :
    renegarBlockWidthFromRight shape stage = (renegarBlockFromRight shape stage active).2 :=
  renegarBlockWidthFromRight_get shape active

private theorem describes_cast {p : RenegarBlockParameters} {a b : List RealBlock}
    (e : a = b) (S : BlockState a) :
    p.Describes (e ▸ S : BlockState b) ↔ p.Describes S := by
  cases e
  rfl

private theorem truth_cast {a b : List RealBlock} (e : a = b) (S : BlockState a) (x : ℝ) :
    quantifyRealBlocks b (e ▸ S : BlockState b).truth x = quantifyRealBlocks a S.truth x := by
  cases e
  rfl

/-- The original Boolean matrix has the initial static description. -/
theorem RealQEFormula.initial_blockParameters_describes (formula : RealQEFormula)
    (degree width : ℕ) (fits : formula.Fits degree width) :
    (renegarInitialBlockParameters (formula.shape degree width)).Describes (BlockState.ofFormula
      formula) :=
  ⟨rfl, fits.1, formula.input_weight_le degree width _ le_rfl fits⟩

end PolynomialSystems
