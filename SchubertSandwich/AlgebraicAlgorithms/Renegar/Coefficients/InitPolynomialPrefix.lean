import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.InitContents
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Convolution

/-! # The initial bank supplies conventional modular polynomial prefixes -/

namespace RelativizedClasses

open PolynomialSystems

/-- With the common width exponent, each atom's entire initial bank is the
same coefficient prefix used by the polynomial arithmetic schedules. -/
theorem renegarInitSchedule_atomPrefix (formula : RealQEFormula) (degree width q radix : ℕ)
    (fits : formula.Fits degree width) (radixTwo : 1 < radix) (radixLarge : degree < radix)
    (atom : Fin formula.atomCount) :
    let shape := formula.shape degree width
    (fun address => (renegarInitSchedule shape q q radix).circuit.eval
      (renegarLiteralBits formula degree width) (renegarInitAtomBitIndex shape q q atom address)) =
      polynomialPrefixBits (radixWordPolynomial (q := q) radix (formula.polynomial atom)) := by
  intro shape
  funext address
  obtain ⟨slot, bit, position⟩ := exists_block_address (show Fin (2 ^ q * 2 ^ q) from address)
  have addressEq : address = polynomialPrefixAddress slot bit := Fin.ext position
  subst address
  change (renegarInitSchedule shape q q radix).circuit.eval (renegarLiteralBits formula
    degree width)
      (renegarInitCoefficientIndex shape q q atom slot bit) =
    polynomialPrefixBits (radixWordPolynomial (q := q) radix (formula.polynomial atom))
      (polynomialPrefixAddress slot bit)
  rw [renegarInitSchedule_coeff formula degree width q q radix fits radixTwo radixLarge
    atom slot bit,
    polynomialPrefixBits_at, Polynomial.coeff_map]
  rfl

end RelativizedClasses
