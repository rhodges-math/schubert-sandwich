import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.DerivLeafBounds
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.SquarefreeLayers
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Factor

/-! # The first multiplicity layer is the squarefree coordinate projection -/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

private theorem integerDerivativePrefixFactor_one (p : ℤ[X]) (size : ℕ) :
    integerDerivativePrefixFactor p 1 size = p := by
  have leaf (j : ℕ) : integerDerivativePrefixLeaf p 1 size j = p := by
    unfold integerDerivativePrefixLeaf
    by_cases h : j < 1
    · have hz : j = 0 := by omega
      rw [ite_eq_left h, hz, Function.iterate_zero_apply, integerGcdPair_self]
    · rw [ite_eq_right h]
  have tree (t b : ℕ) : integerGcdTree size (integerDerivativePrefixLeaf p 1 size) t b = p := by
    induction t generalizing b with
    | zero => exact leaf b
    | succ t ih =>
      rw [integerGcdTree, ih, ih, integerGcdPair_self]
  exact tree _ _

/-- Normalizing the first integral layer yields exactly the squarefree projection's signed
numerator. -/
theorem integralDerivativeLayer_one_projection {p : ℤ[X]} (hp : p ≠ 0) :
    integralDerivativeLayer p 1 =
      integralScaledCoefficients (neffProjectionFactor p) p.leadingCoeff := by
  let f := Int.castRingHom ℚ
  let P := p.map f
  let F := derivativePrefixFactor P 1
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff (show Function.Injective f from
    Int.cast_injective)).mpr hp
  have hF : F ≠ 0 := fun h => hP (zero_dvd_iff.mp (h ▸ derivativePrefixFactor_dvd P 1))
  have hN := integerDerivativePrefixFactor_normalize (p := p) (size := p.natDegree+p.natDegree)
    le_rfl 1
  rw [integerDerivativePrefixFactor_one] at hN
  change integralScaledCoefficients (normalize (determinantSquarefreePart F)) p.leadingCoeff =
    integralScaledCoefficients (normalize (determinantSquarefreePart P)) p.leadingCoeff
  rw [determinantSquarefreePart_eq hF, determinantSquarefreePart_eq hP,
    normalize_neffSquarefreePart_congr hF hP hN.symm]

/-- The physical first layer needs only the sign of the original leading word to form the split
numerator. -/
theorem neffSplitNumerator_eq_integralLayer {p : ℤ[X]} (hp : p ≠ 0) :
    neffProjectionSplitNumerator p =
      if p.leadingCoeff < 0 then -integralDerivativeLayer p 1 else integralDerivativeLayer p 1 := by
  rw [integralDerivativeLayer_one_projection hp]
  rfl

end RelativizedClasses
