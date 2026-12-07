import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.ClockedUniform
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ExpandedShape
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.PaddingResource
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Uniformity

/-! # Convert expanded-shape Renegar directories to the public binary interface -/

namespace Schubert

open Complexity PolynomialSystems RelativizedClasses

private theorem expandedRenegarShape_length (formula : RealQEFormula) (degree width limit : ℕ)
    (within : formula.blocks.length ≤ limit) :
    let raw := (formula.shape degree width).wire
    (qeExpandedShapeWord limit raw).length ≤
      (2 * (6 * limit + 20) + 2) * (formula.geometrySize degree + (width + 2).size + 2) := by
  intro raw
  let resource := formula.geometrySize degree + (width + 2).size + 2
  have shape := realQEFormula_shape_length formula degree width limit within
  have decoded := qeDecodedShape_wire (formula.shape degree width) limit within
  unfold qeExpandedShapeWord
  rw [pair_length, List.length_replicate]
  change 2 * raw.length + 2 + (qeDecodedShape limit (formula.shape degree width).wire).geometrySize
    ≤ _
  rw [decoded]
  change 2 * raw.length + 2 + formula.geometrySize degree ≤
    (2 * (6 * limit + 20) + 2) * resource
  rw [Nat.add_mul, Nat.mul_assoc]
  change raw.length ≤ (6 * limit + 20) * resource at shape
  have small : 2 + formula.geometrySize degree ≤ 2 * resource := by unfold resource; omega
  have rawSize := Nat.mul_le_mul_left 2 shape
  omega

/-- An expanded-shape directory gives Renegar's indexed log-space uniformity
on the original binary shape header with the original literal word. -/
theorem renegarUniform_of_expandedDirectories
    (layered : ∀ blockBound : ℕ, ∃ (geometryPower resourcePower : ℕ)
        (family : List Bool → LayerSchedule), LayerDirectory family ∧
      ∀ (formula : RealQEFormula) (degreeBound coefficientWidth : ℕ),
        formula.blocks.length ≤ blockBound → formula.Fits degreeBound coefficientWidth →
        let raw := (formula.shape degreeBound coefficientWidth).wire
        let stage := (family (qeExpandedShapeWord blockBound raw)).circuit
        let geometry := formula.geometrySize degreeBound
        let resource := geometry + (coefficientWidth + 2).size + 2
        let factor := 2 ^ ((geometry + 2) ^ geometryPower)
        let literals := formula.inputWord degreeBound coefficientWidth
        stage.depth ≤ resource ^ resourcePower ∧ stage.width ≤ 2 ^ resource ^ resourcePower ∧
        ∃ (output : RealQEOutput) (lengthEq : literals.length = stage.literalCount),
          output.Represents formula ∧ RenegarOutputBounds output factor coefficientWidth ∧
          List.ofFn (fun i => stage.eval (fun j => literals.get (Fin.cast lengthEq.symm j)) i) =
            output.outputWord factor coefficientWidth) :
    RenegarUniformQuantifierElimination := by
  intro blockBound
  obtain ⟨geometryPower, oldPower, family, directory, correct⟩ := layered blockBound
  obtain ⟨padding, uniform⟩ := directory.logSpaceUniform_padding_clock
    (qeDecodedGeometry_directory blockBound)
  let shapeFactor := 2 * (6 * blockBound + 20) + 2
  let power := (max oldPower 1 + (shapeFactor + 5)) * (padding + 1)
  have grows : oldPower ≤ power := by
    have e : oldPower ≤ max oldPower 1 := le_max_left _ _
    have m := Nat.le_mul_of_pos_right (max oldPower 1 + (shapeFactor + 5))
      (show 0 < padding + 1 by omega)
    unfold power
    omega
  refine ⟨geometryPower, power,
    fun raw => (directoryPaddedSchedule family padding (qeExpandedShapeWord blockBound
      raw)).circuit,
    uniform, fun formula degree width blocks fits => ?_⟩
  obtain ⟨depthBound, widthBound, output, lengthEq, represents, height, evaluates⟩ :=
    correct formula degree width blocks fits
  let raw := (formula.shape degree width).wire
  let internal := qeExpandedShapeWord blockBound raw
  let resource := formula.geometrySize degree + (width + 2).size + 2
  have positive : 0 < resource := by unfold resource; omega
  have padded := directoryPaddedWidth_resource padding (show 2 ≤ resource by unfold resource; omega)
    (expandedRenegarShape_length formula degree width blockBound blocks) depthBound widthBound
  refine ⟨depthBound.trans (Nat.pow_le_pow_right positive grows), padded,
    output, lengthEq, represents, height, ?_⟩
  let literals := formula.inputWord degree width
  have readout :
      (fun i => (directoryPaddedSchedule family padding internal).circuit.eval
        (fun j => literals.get (Fin.cast lengthEq.symm j)) i) =
      (fun i => (family internal).circuit.eval (fun j => literals.get (Fin.cast lengthEq.symm
        j)) i) :=
    funext (directoryPaddedSchedule_eval family padding internal _)
  exact (congrArg List.ofFn readout).trans evaluates

end Schubert
