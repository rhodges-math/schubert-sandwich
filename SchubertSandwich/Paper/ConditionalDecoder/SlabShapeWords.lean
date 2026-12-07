import SchubertSandwich.Paper.ConditionalDecoder.SlabCanonicalFormula
import SchubertSandwich.Paper.ConditionalDecoder.QEHeaderWords

/-! # Assemble the shape of the one-block degree-two chart query -/

namespace Sandwich

open Complexity PolynomialSystems MvPolynomial

/-- The elimination shape depends only on chart and slab cardinalities and the coefficient word
width. -/
def slabQueryShape (free gates d width : ℕ) : RealQEShape :=
  let count := free + (d + d) + gates
  let equations := gates + (1 + d)
  let choices := d * 2
  let shared := free * 2 + (free * 2 + d * 3) + 1
  { blocks := [(.exists', count)]
    atomCount := choices * equations + shared
    degreeBound := 2
    coefficientWidth := width
    formulaSize := 2 * shared + (2 * equations + 2) * choices + 3 }

/-- Every numeric shape length except the coefficient width is written in unary in polynomial
time. -/
theorem slabQueryShape_sizes_unary {F G D W : List Bool → ℕ}
    (hf : UnaryFn F) (hg : UnaryFn G) (hd : UnaryFn D) :
    let shape := fun x => slabQueryShape (F x) (G x) (D x) (W x)
    UnaryFn (fun x => quantifiedVariableCount (shape x).blocks) ∧
      UnaryFn (fun x => (shape x).atomCount) ∧ UnaryFn (fun x => (shape x).formulaSize) := by
  have _vars := (hf.add (hd.add hd)).add hg
  have eqs := hg.add ((UnaryFn.const 1).add hd)
  have choices := hd.mul (UnaryFn.const 2)
  have f₂ := hf.mul (UnaryFn.const 2)
  have shared := (f₂.add (f₂.add (hd.mul (UnaryFn.const 3)))).add (UnaryFn.const 1)
  have atoms := (choices.mul eqs).add shared
  have syntaxSize := (((UnaryFn.const 2).mul shared).add
    ((((UnaryFn.const 2).mul eqs).add (UnaryFn.const 2)).mul choices)).add (UnaryFn.const 3)
  refine ⟨?_, atoms, syntaxSize⟩
  simpa only [slabQueryShape, quantifiedVariableCount, Nat.add_zero] using _vars

end Sandwich
