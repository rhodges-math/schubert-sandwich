import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.Formula
import SchubertSandwich.Paper.ConditionalDecoder.SlabShapeWords

/-! # The compact degree-two shape with one row wire per direction -/

namespace Sandwich
open Complexity PolynomialSystems MvPolynomial

/-- The number of quantified variables increases by the number of free directions. -/
def squaredSlabQueryShape (free gates d width : ℕ) : RealQEShape :=
  { slabQueryShape free gates d width with blocks := [(.exists', squaredSlabVars free gates d)] }

/-- The explicit header matches the atom and Boolean syntax sizes of the squared formula. -/
theorem squaredChartSlabFormula_shape {ι : Type*} {f d : ℕ}
    (p : TargetRationalProgram ι) (free : ι ≃ Fin f)
    (q : TargetSlabAtomLabel p d → MvPolynomial (Fin (squaredSlabVars f p.size d + 1)) ℤ)
    (width : ℕ) :
    (squaredChartSlabFormula p free q).shape 2 width =
      squaredSlabQueryShape f p.size d width := by
  unfold RealQEFormula.shape squaredChartSlabFormula squaredSlabQueryShape slabQueryShape
  dsimp only [RealQEFormula.oneExists]
  rw [orderedSlabSyntax_size]

/-- The new quantified-variable and syntax cardinalities can be written in unary. -/
theorem squaredSlabShape_sizes_unary {F G D W : List Bool → ℕ}
    (hf : UnaryFn F) (hg : UnaryFn G) (hd : UnaryFn D) :
    let shape := fun x => squaredSlabQueryShape (F x) (G x) (D x) (W x)
    UnaryFn (fun x => quantifiedVariableCount (shape x).blocks) ∧
      UnaryFn (fun x => (shape x).atomCount) ∧ UnaryFn (fun x => (shape x).formulaSize) := by
  have vars := (((hf.add (hd.add hd)).add hg).add hf)
  obtain ⟨_, ha, hs⟩ := slabQueryShape_sizes_unary (W := W) hf hg hd
  refine ⟨?_, ha, hs⟩
  simpa only [squaredSlabQueryShape, squaredSlabVars, quantifiedVariableCount, Nat.add_zero] using
    vars

end Sandwich
