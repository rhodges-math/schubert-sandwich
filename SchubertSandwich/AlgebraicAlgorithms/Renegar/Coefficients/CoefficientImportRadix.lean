import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.CoefficientImportResults
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Polynomial

/-! # The coefficient loader agrees with univariate radix substitution -/

namespace PolynomialSystems

private theorem ofDigits_recover (base : ℕ) (positive : 0 < base) (digits address : ℕ)
    (bound : address < base ^ digits) :
    Nat.ofDigits base (List.ofFn (fun i : Fin digits => address / base ^ i.val % base)) =
      address := by
  induction digits generalizing address with
  | zero =>
    have h : address = 0 := by simpa using bound
    simp [h]
  | succ digits ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons]
    have tail : (fun i : Fin digits => address / base ^ i.succ.val % base) =
        fun i => address / base / base ^ i.val % base := by
      funext i
      rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
    rw [tail, ih (address / base)]
    · simpa using Nat.mod_add_div address base
    · apply (Nat.div_lt_iff_lt_mul positive).2
      simpa only [pow_succ] using bound

/-- The dense encoder's exponent digits recover its original slot under radix substitution. -/
theorem RealQEShape.radixExponent_denseMonomial (shape : RealQEShape)
    (slot : Fin shape.coefficientCount) :
    radixExponent (shape.degreeBound + 1)
      ((PolynomialSystems.denseMonomial) (quantifiedVariableCount shape.blocks + 1)
        (shape.degreeBound + 1) slot.val) = slot.val := by
  change Nat.ofDigits (shape.degreeBound + 1)
    (List.ofFn (fun i : Fin (quantifiedVariableCount shape.blocks + 1) =>
      slot.val / (shape.degreeBound + 1) ^ i.val % (shape.degreeBound + 1))) = _
  exact ofDigits_recover _ (by omega) _ _ slot.isLt

/-- The coefficient included in the dense shape word is the coefficient at the
same address of the substituted univariate polynomial. -/
theorem RealQEFormula.denseCoefficient_eq_radix (formula : RealQEFormula) (degree width : ℕ)
    (fits : formula.Fits degree width) (atom : Fin formula.atomCount)
    (slot : Fin (formula.shape degree width).coefficientCount) :
    formula.denseCoefficient degree atom slot.val =
      (radixPolynomial (degree + 1) (formula.polynomial atom)).coeff slot.val := by
  let shape := formula.shape degree width
  let p := formula.polynomial atom
  let e := (PolynomialSystems.denseMonomial) (quantifiedVariableCount formula.blocks + 1)
    (degree + 1) slot.val
  change p.coeff e = (radixPolynomial (degree + 1) p).coeff slot.val
  by_cases positive : 0 < degree
  · have hAddress : radixExponent (degree + 1) e = slot.val :=
      shape.radixExponent_denseMonomial slot
    rw [← hAddress]
    symm
    apply coeff_radixPolynomial _ (by omega) _ (Nat.lt_succ_of_le (fits.1 atom))
    intro i
    change slot.val / (degree + 1) ^ i.val % (degree + 1) < degree + 1
    exact Nat.mod_lt _ (Nat.succ_pos _)
  · have hdegree : degree = 0 := by omega
    have he : e = 0 := by
      ext i
      change slot.val / (degree + 1) ^ i.val % (degree + 1) = 0
      simp only [hdegree, Nat.zero_add, Nat.one_pow, Nat.div_one, Nat.mod_one]
    have hslot : slot.val = 0 := by
      have h := slot.isLt
      change slot.val < (degree + 1) ^ (quantifiedVariableCount formula.blocks + 1) at h
      simpa [hdegree] using h
    have hp : p.totalDegree = 0 := Nat.le_zero.mp (hdegree ▸ fits.1 atom)
    rw [he, hslot]
    conv_rhs => rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp]
    rw [radixPolynomial, MvPolynomial.eval₂Hom_C, Polynomial.coeff_C_zero]

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems

/-- Each modular coefficient word uses the exponent of the univariate radix polynomial as its
index. -/
theorem renegarCoefficientImportSchedule_radix (formula : RealQEFormula) (degree width q : ℕ)
    (fits : formula.Fits degree width) (atom : Fin formula.atomCount)
    (monomial : Fin (formula.shape degree width).coefficientCount) (bit : Fin (2 ^ q)) :
    let shape := formula.shape degree width
    (renegarCoefficientImportSchedule shape q).circuit.eval (renegarLiteralBits formula
      degree width)
      (renegarCoefficientIndex shape q (renegarCoefficientRow shape atom monomial) bit) =
      modularBit ((radixPolynomial (degree + 1) (formula.polynomial atom)).coeff monomial.val :
        ZMod (2 ^ (2 ^ q))) bit := by
  intro shape
  apply (renegarCoefficientImportSchedule_coeff formula degree width q fits atom monomial bit).trans
  exact congrArg (fun z : ℤ => modularBit (z : ZMod (2 ^ (2 ^ q))) bit)
    (formula.denseCoefficient_eq_radix degree width fits atom monomial)

end RelativizedClasses
