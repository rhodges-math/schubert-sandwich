import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.ScalarPowers
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.HomogeneousTaylor
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.HomogeneousPowerSum

/-! # An unreduced fraction program for Neff's finite Taylor panels -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

namespace GaussianScaledPolynomial

/-- Negation preserves the single denominator. -/
noncomputable def neg (p : GaussianScaledPolynomial) : GaussianScaledPolynomial :=
  ⟨-p.numerator, p.denominator, p.denominator_pos⟩

/-- Negating a fraction polynomial negates its interpreted polynomial value. -/
@[simp] theorem value_neg (p : GaussianScaledPolynomial) :
    p.neg.value = -p.value := by
  let scalar : GaussianRational[X] := C (algebraMap ℚ GaussianRational (1 / (p.denominator : ℚ)))
  let f := gaussianNumeratorEmbedding
  change scalar * (-p.numerator).map f = -(scalar * p.numerator.map f)
  rw [Polynomial.map_neg]
  exact _root_.mul_neg scalar (p.numerator.map f)

/-- The exact Taylor jet expressed by two shifts and one common-denominator power sum. -/
noncomputable def panelJet (p q : GaussianScaledPolynomial) (left : GaussianFraction)
    (pDegree qDegree order : ℕ) : GaussianScaledPolynomial :=
  let A := p.taylorCommonDenominator left pDegree
  let B := q.taylorCommonDenominator left qDegree
  let inv := constant (B.readCoeff 0).inv
  let R := (constant (GaussianFraction.ofInt 1 0)).add (inv.mul B).neg
  (A.mul inv).mul (R.powerSum order)

/-- Its value agrees with the centered quotient jet. -/
theorem panelJet_value {p q : GaussianScaledPolynomial}
    (left : GaussianFraction) {pDegree qDegree : ℕ} (order : ℕ)
    (hp : p.numerator.natDegree ≤ pDegree) (hq : q.numerator.natDegree ≤ qDegree) :
    (panelJet p q left pDegree qDegree order).value =
      (quotientGeometricPolynomial p.value q.value left.value order).taylor left.value := by
  unfold panelJet
  rw [quotientGeometricPolynomial_taylor]
  dsimp only
  simp only [value_mul, value_powerSum, value_add, value_neg, value_constant,
    GaussianFraction.value_inv, ← coeff_value, value_taylorCommonDenominator left hp,
    value_taylorCommonDenominator left hq, GaussianFraction.value_ofInt, sub_eq_add_neg]
  rfl

end GaussianScaledPolynomial

/-- Integrate the finite jet with denominator-cleared sums of rational coordinates. -/
noncomputable def fractionTaylorPanel (p q : GaussianScaledPolynomial)
    (left right : GaussianFraction) (pDegree qDegree order : ℕ) : GaussianFraction :=
  let jet := GaussianScaledPolynomial.panelJet p q left pDegree qDegree order
  let step := right.add left.neg
  GaussianFraction.sumBank fun j : Fin (order + 1) =>
    let term := jet.readCoeff j.val
    let inverseIndex := (GaussianFraction.ofInt (j.val + 1 : ℤ) 0).inv
    term.mul ((step.pow (j.val + 1)).mul inverseIndex)

/-- The program gives exactly the rational Taylor panel used in Neff's integral estimate. -/
theorem fractionTaylorPanel_value {p q : GaussianScaledPolynomial}
    (left right : GaussianFraction) {pDegree qDegree : ℕ} (order : ℕ)
    (hp : p.numerator.natDegree ≤ pDegree) (hq : q.numerator.natDegree ≤ qDegree) :
    (fractionTaylorPanel p q left right pDegree qDegree order).value =
      quotientTaylorPanel p.value q.value left.value right.value order := by
  unfold fractionTaylorPanel
  rw [GaussianFraction.value_sumBank, quotientTaylorPanel]
  have hj := GaussianScaledPolynomial.panelJet_value left order hp hq
  simp only [GaussianFraction.value_mul, GaussianFraction.value_pow, GaussianFraction.value_add,
    GaussianFraction.value_neg, GaussianFraction.value_inv, GaussianFraction.value_ofInt, ←
    GaussianScaledPolynomial.coeff_value, hj, sub_eq_add_neg]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hidx : (⟨((j.val + 1 : ℤ) : ℚ), 0⟩ : GaussianRational) =
      (j.val : GaussianRational) + 1 := by
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  simp only [Int.cast_zero]
  rw [hidx, ← div_eq_mul_inv]

end PolynomialSystems
