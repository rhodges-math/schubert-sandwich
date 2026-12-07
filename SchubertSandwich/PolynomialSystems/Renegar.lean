import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Real.Basic

/-! # Quantifier elimination in one free real variable

Integer coefficients, explicit Boolean syntax, and prenex blocks describe
the input. The output uses a finite disjunction of conjunctions of signs
of univariate integer polynomials.
-/

namespace PolynomialSystems

/-- A sign test on a polynomial value. -/
inductive SignTest
  | lt | le | eq | ne | ge | gt
  deriving DecidableEq

/-- Interpret a sign test against zero. -/
def SignTest.holds (test : SignTest) (x : ℝ) : Prop :=
  match test with
  | .lt => x < 0
  | .le => x ≤ 0
  | .eq => x = 0
  | .ne => x ≠ 0
  | .ge => 0 ≤ x
  | .gt => 0 < x

/-- Boolean expressions over a finite list of reusable atomic predicates. -/
inductive SignFormula (atoms : ℕ)
  | truth (value : Bool)
  | atom (index : Fin atoms)
  | neg (body : SignFormula atoms)
  | conj (left right : SignFormula atoms)
  | disj (left right : SignFormula atoms)

/-- Interpret a Boolean expression under an assignment to its atoms. -/
def SignFormula.holds {atoms : ℕ} (values : Fin atoms → Prop) :
    SignFormula atoms → Prop
  | .truth value => value = true
  | .atom index => values index
  | .neg body => ¬body.holds values
  | .conj left right => left.holds values ∧ right.holds values
  | .disj left right => left.holds values ∨ right.holds values

/-- The number of nodes in the syntax tree, counting repeated occurrences. -/
def SignFormula.size {atoms : ℕ} : SignFormula atoms → ℕ
  | .truth _ | .atom _ => 1
  | .neg body => body.size + 1
  | .conj left right | .disj left right => left.size + right.size + 1

/-- The quantifier of a block of real variables. -/
inductive RealQuantifier
  | exists' | forall'
  deriving DecidableEq

/-- The ordinary interpretation of a block quantifier. -/
def RealQuantifier.holds {width : ℕ} (q : RealQuantifier)
    (body : (Fin width → ℝ) → Prop) : Prop :=
  match q with
  | .exists' => ∃ values, body values
  | .forall' => ∀ values, body values

/-- The total number of real variables in a list of quantified blocks. -/
def quantifiedVariableCount : List (RealQuantifier × ℕ) → ℕ
  | [] => 0
  | (_, width) :: blocks => width + quantifiedVariableCount blocks

/-- Interpret the quantifier prefix, leaving the last coordinate free. -/
def quantifyRealBlocks :
    (blocks : List (RealQuantifier × ℕ)) →
    ((Fin (quantifiedVariableCount blocks + 1) → ℝ) → Prop) → ℝ → Prop
  | [], body, x => body (fun _ => x)
  | (q, width) :: blocks, body, x =>
    q.holds fun values : Fin width → ℝ =>
      quantifyRealBlocks blocks (fun rest =>
        body (fun i => Fin.append values rest
          (Fin.cast (Nat.add_assoc width (quantifiedVariableCount blocks) 1) i))) x

/-- A prenex integer-polynomial formula with one free real variable. -/
structure RealQEFormula where
  /-- Quantifier and variable count of each block, in prefix order. -/
  blocks : List (RealQuantifier × ℕ)
  /-- Number of stored atomic predicates. -/
  atomCount : ℕ
  /-- The polynomial of each atom, with the free variable last. -/
  polynomial : Fin atomCount → MvPolynomial (Fin (quantifiedVariableCount blocks + 1)) ℤ
  /-- Relation to zero used by each atom. -/
  sign : Fin atomCount → SignTest
  /-- Boolean syntax over the stored atoms. -/
  formula : SignFormula atomCount

/-- The set described by the quantified input formula. -/
def RealQEFormula.holds (input : RealQEFormula) (x : ℝ) : Prop :=
  quantifyRealBlocks input.blocks (fun values =>
    input.formula.holds (fun i =>
      (input.sign i).holds (MvPolynomial.eval₂ (Int.castRingHom ℝ) values
        (input.polynomial i)))) x

/-- The polynomial parameters apart from the lengths of the coefficients. -/
def RealQEFormula.geometrySize (input : RealQEFormula) (degreeBound : ℕ) : ℕ :=
  quantifiedVariableCount input.blocks + input.atomCount + input.formula.size + degreeBound + 1

/-- Binary magnitude width, allowing one digit for zero. -/
def integerMagnitudeWidth (value : ℤ) : ℕ := value.natAbs.log2 + 1

/-- The degree cap and coefficient width apply to every input polynomial. -/
def RealQEFormula.Fits (input : RealQEFormula) (degreeBound coefficientWidth : ℕ) : Prop :=
  (∀ i, (input.polynomial i).totalDegree ≤ degreeBound) ∧
  ∀ i m, integerMagnitudeWidth ((input.polynomial i).coeff m) ≤ coefficientWidth

/-- A univariate integer polynomial with a sign test against zero. -/
structure UnivariateSignAtom where
  /-- The polynomial evaluated at the free variable. -/
  polynomial : Polynomial ℤ
  /-- Relation to zero applied to the polynomial value. -/
  sign : SignTest

/-- Interpret a univariate integer-polynomial sign test over the reals. -/
def UnivariateSignAtom.holds (atom : UnivariateSignAtom) (x : ℝ) : Prop :=
  atom.sign.holds (atom.polynomial.eval₂ (Int.castRingHom ℝ) x)

/-- A quantifier-free formula in disjunctive normal form. -/
abbrev RealQEOutput := List (List UnivariateSignAtom)

/-- A real number satisfies the formula when it satisfies every test of some clause. -/
def RealQEOutput.holds (output : RealQEOutput) (x : ℝ) : Prop :=
  ∃ clause ∈ output, ∀ atom ∈ clause, UnivariateSignAtom.holds atom x

/-- Equality of the real subsets described by the input and output. -/
def RealQEOutput.Represents (output : RealQEOutput) (input : RealQEFormula) : Prop :=
  ∀ x, output.holds x ↔ input.holds x

/-- Renegar's bounds on output size, degree, and coefficient width. -/
def RenegarOutputBounds (output : RealQEOutput) (factor inputWidth : ℕ) : Prop :=
  output.length ≤ factor ∧ output.flatten.length ≤ factor ∧
  ∀ atom ∈ output.flatten,
    atom.polynomial.natDegree ≤ factor ∧
    ∀ i, integerMagnitudeWidth (atom.polynomial.coeff i) ≤ (inputWidth + 1) * factor

/-- The elimination and output bounds for a fixed number of quantifier blocks.

The exponent is uniform over all formulas in the fixed-block family. Polynomial
bounds on the input dimensions, syntactic size, and degrees therefore give
singly exponential bounds on the output count and degree. The output
coefficient widths grow by at most the same factor times the input width plus
one. -/
def RenegarQuantifierElimination : Prop :=
  ∀ blockBound : ℕ, ∃ power : ℕ, ∀ (input : RealQEFormula) (degreeBound coefficientWidth : ℕ),
    input.blocks.length ≤ blockBound → input.Fits degreeBound coefficientWidth →
    ∃ output : RealQEOutput, output.Represents input ∧
      RenegarOutputBounds output (2 ^ ((input.geometrySize degreeBound + 2) ^ power))
        coefficientWidth

end PolynomialSystems
