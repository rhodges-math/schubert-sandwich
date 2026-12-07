import SchubertSandwich.Paper.ConditionalDecoder.IntegralGateAtoms
import SchubertSandwich.PolynomialSystems.DecoderEncoding.IntegerCoeffBounds

/-! # Coefficient bounds for the cleared arithmetic gates -/

noncomputable section

namespace Sandwich

open PolynomialSystems RealAlgebraicSets

/-- A gate equation has at most three terms and constant coefficients of the declared width. -/
theorem TargetRationalProgram.integralEquation_coeff_le {ι ρ : Type*} (p : TargetRationalProgram ι)
    (literals : Fin p.size → ℚ) {bits : ℕ}
    (hl : ∀ i r, p.gate i = .constant r →
      (literals i).num.natAbs.size + (literals i).den.size ≤ bits)
    (input : ι → ρ) (i : Fin p.size) :
    CoeffMagnitudeLe (p.integralEquation literals input i) (3 * 2 ^ bits) := by
  let j : ρ ⊕ Fin p.size := .inr i
  have hp : 0 < (2 : ℕ) ^ bits := by positivity
  cases hg : p.gate i with
  | constant r =>
    have hb := hl i r hg
    have hn : (literals i).num.natAbs < 2 ^ bits := Nat.size_le.mp (by omega)
    have hd : (literals i).den < 2 ^ bits := Nat.size_le.mp (by omega)
    simp only [TargetRationalProgram.integralEquation, hg]
    refine ((CoeffMagnitudeLe.coordinate j).mul_constant _ |>.sub
      (CoeffMagnitudeLe.constant _)).mono ?_
    simp only [Int.natAbs_natCast, mul_one]
    omega
  | add a b =>
    simp only [TargetRationalProgram.integralEquation, hg, Function.comp_apply]
    refine ((CoeffMagnitudeLe.coordinate j).sub ((CoeffMagnitudeLe.coordinate _).add
      (CoeffMagnitudeLe.coordinate _))).mono ?_
    omega
  | sub a b =>
    simp only [TargetRationalProgram.integralEquation, hg, Function.comp_apply]
    refine ((CoeffMagnitudeLe.coordinate j).sub ((CoeffMagnitudeLe.coordinate _).sub
      (CoeffMagnitudeLe.coordinate _))).mono ?_
    omega
  | mul a b =>
    simp only [TargetRationalProgram.integralEquation, hg, Function.comp_apply]
    refine ((CoeffMagnitudeLe.coordinate j).sub (CoeffMagnitudeLe.variables_mul _ _)).mono ?_
    omega
  | div a b =>
    simp only [TargetRationalProgram.integralEquation, hg, Function.comp_apply]
    refine ((CoeffMagnitudeLe.variables_mul j _).sub (CoeffMagnitudeLe.coordinate _)).mono ?_
    omega

end Sandwich
