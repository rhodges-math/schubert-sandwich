import SchubertSandwich.PolynomialSystems.RenegarEncoding
import SchubertSandwich.RelativizedClasses.IndexedParallel

/-! # Uniform bit bounds for real quantifier elimination

For a fixed bound on the number of blocks, the parallel circuit has a log-space connection
description in the shape alone. The same circuit handles every polynomial and Boolean formula
of that shape.
-/

namespace Schubert

open PolynomialSystems RelativizedClasses

/-- Renegar's one-variable elimination with degree and bit bounds and log-space uniformity.
The output slots and the circuit dimensions have independent polynomial exponents. -/
def RenegarUniformQuantifierElimination : Prop :=
  ∀ blockBound : ℕ, ∃ (geometryPower resourcePower : ℕ) (family : ParallelBitFamily),
    LogSpaceUniform family ∧
    ∀ (input : RealQEFormula) (degreeBound coefficientWidth : ℕ),
      input.blocks.length ≤ blockBound → input.Fits degreeBound coefficientWidth →
      let circuit := family (input.shape degreeBound coefficientWidth).wire
      let geometry := input.geometrySize degreeBound
      let resource := geometry + (coefficientWidth + 2).size + 2
      let factor := 2 ^ ((geometry + 2) ^ geometryPower)
      let literals := input.inputWord degreeBound coefficientWidth
      circuit.depth ≤ resource ^ resourcePower ∧ circuit.width ≤ 2 ^ (resource ^ resourcePower) ∧
      ∃ (output : RealQEOutput) (length_eq : literals.length = circuit.literalCount),
        output.Represents input ∧ RenegarOutputBounds output factor coefficientWidth ∧
        List.ofFn (fun i => circuit.eval (fun j => literals.get (Fin.cast length_eq.symm j)) i) =
          output.outputWord factor coefficientWidth

end Schubert
