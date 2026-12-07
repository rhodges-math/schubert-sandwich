import SchubertSandwich.Paper.ConditionalDecoder.IntegralGateAtoms
import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabInequalities

/-! # Linear and quadratic monomial tests for the short chart coefficients -/

noncomputable section

namespace Sandwich

open MvPolynomial RealAlgebraicSets

variable {ι ρ ν : Type*} {d : ℕ} (p : TargetRationalProgram ι)

/-- The coefficient test for one wire in a degree-one term. -/
def linearWireCoefficient [DecidableEq ν] (e : ν →₀ ℕ) (i : ν) : ℤ :=
  if Finsupp.single i 1 = e then 1 else 0

/-- The coefficient test for two wires in a degree-two term, allowing repeated references. -/
def quadraticWireCoefficient [DecidableEq ν] (e : ν →₀ ℕ) (i j : ν) : ℤ :=
  if Finsupp.single i 1 + Finsupp.single j 1 = e then 1 else 0

/-- A variable contributes its unit coefficient at precisely its own monomial. -/
theorem coeff_X_wire [DecidableEq ν] (e : ν →₀ ℕ) (i : ν) :
    (X i : MvPolynomial ν ℤ).coeff e = linearWireCoefficient e i :=
  coeff_X i e

/-- A quadratic product contributes its unit coefficient at the sum of its exponents. -/
theorem coeff_mulX_wire [DecidableEq ν] (e : ν →₀ ℕ) (i j : ν) :
    (X i * X j : MvPolynomial ν ℤ).coeff e = quadraticWireCoefficient e i j := by
  simp only [X, monomial_mul_monomial, one_mul, coeff_monomial, quadraticWireCoefficient]

/-- A gate equation uses the signed sum of at most three compact coefficient tests. -/
def integralGateCoefficient [DecidableEq ν] (wire : ρ ⊕ Fin p.size → ν)
    (literals : Fin p.size → ℚ) (input : ι → ρ) (i : Fin p.size) (e : ν →₀ ℕ) : ℤ :=
  let read := wire ∘ p.wire input i
  let out := wire (.inr i)
  let u := linearWireCoefficient e out
  match p.gate i with
  | .constant _ => (literals i).den * u - (if 0 = e then (literals i).num else 0)
  | .add a b => u - (linearWireCoefficient e (read a) + linearWireCoefficient e (read b))
  | .sub a b => u - (linearWireCoefficient e (read a) - linearWireCoefficient e (read b))
  | .mul a b => u - quadraticWireCoefficient e (read a) (read b)
  | .div a b => quadraticWireCoefficient e out (read b) - linearWireCoefficient e (read a)

/-- The local gate coefficient tests give the exact coefficient after naming the wires. -/
theorem integralGateCoefficient_spec [DecidableEq ν] (wire : ρ ⊕ Fin p.size → ν)
    (literals : Fin p.size → ℚ) (input : ι → ρ) (i : Fin p.size) (e : ν →₀ ℕ) :
    (rename wire (p.integralEquation literals input i)).coeff e =
      integralGateCoefficient p wire literals input i e := by
  cases hg : p.gate i <;>
    simp only [integralGateCoefficient, TargetRationalProgram.integralEquation, hg,
      Function.comp_apply, map_sub, map_add, map_mul, rename_C, rename_X, coeff_sub,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_C_mul, coeff_C, coeff_X_wire, coeff_mulX_wire]

/-- An indexed derivative row only tests one quadratic monomial for each coordinate. -/
theorem integralSlabRow_coefficient [DecidableEq ν]
    (wire : TargetSlabWires (d := d) p → ν) (Dout : Fin d → ι → Fin p.size) (j : ι)
    (e : ν →₀ ℕ) :
    (rename wire (integralSlabRow p Dout j)).coeff e =
      ∑ i : Fin d, quadraticWireCoefficient e
        (wire (.inl (.inr (.inl i)))) (wire (.inr (Dout i j))) := by
  simp only [integralSlabRow, map_sum, map_mul, rename_X, coeff_sum, coeff_mulX_wire]

end Sandwich
