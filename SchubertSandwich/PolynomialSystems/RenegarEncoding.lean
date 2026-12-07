import Mathlib.Data.List.OfFn
import SchubertSandwich.PolynomialSystems.Renegar

/-! # Bit encodings for real quantifier elimination

The shape records the dimensions and bit widths in binary. Given this
shape, the literal word uses dense coefficient blocks of fixed width, with
polynomial exponents in radix equal to one plus the degree cap. The result
has fixed slots for clauses and atoms with presence bits.
-/

namespace PolynomialSystems

/-- The data needed to address an input formula's bits. -/
structure RealQEShape where
  /-- Quantifier and width of each block in prefix order. -/
  blocks : List (RealQuantifier × ℕ)
  /-- Number of signs and polynomial coefficient arrays. -/
  atomCount : ℕ
  /-- Maximum total degree used to set the coefficient array dimensions. -/
  degreeBound : ℕ
  /-- Number of magnitude bits of each signed coefficient. -/
  coefficientWidth : ℕ
  /-- Number of nodes in the prefix Boolean syntax. -/
  formulaSize : ℕ

/-- The algebraic and Boolean size parameters of the shape. -/
def RealQEShape.geometrySize (shape : RealQEShape) : ℕ :=
  quantifiedVariableCount shape.blocks + shape.atomCount + shape.formulaSize +
    shape.degreeBound + 1

/-- The shape of an input at a given degree cap and coefficient width. -/
def RealQEFormula.shape (input : RealQEFormula) (degreeBound coefficientWidth : ℕ) :
    RealQEShape :=
  ⟨input.blocks, input.atomCount, degreeBound, coefficientWidth, input.formula.size⟩

/-- Bits of a natural number, in increasing index order. -/
def fixedNatBits (width value : ℕ) : List Bool :=
  List.ofFn (fun i : Fin width => value.testBit i)

/-- A natural number with a unary width followed by its binary digits. -/
def naturalField (value : ℕ) : List Bool :=
  let width := value.log2 + 1
  List.replicate width true ++ false :: fixedNatBits width value

/-- The tag of a real quantifier. -/
def polarityBit : RealQuantifier → Bool
  | .exists' => false
  | .forall' => true

/-- Self-delimiting widths, with a quantifier and a width for each block. -/
def RealQEShape.wire (shape : RealQEShape) : List Bool :=
  naturalField shape.blocks.length ++
    shape.blocks.flatMap (fun (q, width) => polarityBit q :: naturalField width) ++
    naturalField shape.atomCount ++ naturalField shape.degreeBound ++
    naturalField shape.coefficientWidth ++ naturalField shape.formulaSize

/-- The numerical tag of a sign test in an encoded formula. -/
def signTag : SignTest → ℕ
  | .lt => 0
  | .le => 1
  | .eq => 2
  | .ne => 3
  | .ge => 4
  | .gt => 5

/-- A sign bit followed by the fixed-width magnitude. -/
def signedBits (width : ℕ) (value : ℤ) : List Bool :=
  decide (value < 0) :: fixedNatBits width value.natAbs

/-- The monomial at a given slot in the dense radix enumeration. -/
def denseMonomial (dimension radix index : ℕ) : Fin dimension →₀ ℕ :=
  let exponent (i : Fin dimension) := index / radix ^ i.val % radix
  ⟨Finset.univ.filter (fun i => exponent i ≠ 0), exponent, fun i => by simp⟩

/-- Fixed-width preorder encoding of a propositional sign formula. -/
def formulaWord {atoms : ℕ} : SignFormula atoms → List Bool
  | .truth false => fixedNatBits 3 0 ++ fixedNatBits (atoms.log2 + 1) 0
  | .truth true => fixedNatBits 3 1 ++ fixedNatBits (atoms.log2 + 1) 0
  | .atom index => fixedNatBits 3 2 ++ fixedNatBits (atoms.log2 + 1) index
  | .neg body => fixedNatBits 3 3 ++ fixedNatBits (atoms.log2 + 1) 0 ++ formulaWord body
  | .conj left right =>
    fixedNatBits 3 4 ++ fixedNatBits (atoms.log2 + 1) 0 ++ formulaWord left ++ formulaWord right
  | .disj left right =>
    fixedNatBits 3 5 ++ fixedNatBits (atoms.log2 + 1) 0 ++ formulaWord left ++ formulaWord right

/-- Signs and dense coefficient blocks, followed by the prefix Boolean syntax. -/
def RealQEFormula.inputWord (input : RealQEFormula) (degreeBound coefficientWidth : ℕ) :
    List Bool :=
  let vars := quantifiedVariableCount input.blocks + 1
  let radix := degreeBound + 1
  (List.ofFn (fun i : Fin input.atomCount =>
    fixedNatBits 3 (signTag (input.sign i)) ++
      (List.ofFn (fun j : Fin (radix ^ vars) =>
        signedBits coefficientWidth
          ((input.polynomial i).coeff (denseMonomial vars radix j)))).flatten)).flatten ++
    formulaWord input.formula

/-- The sign and dense coefficients of one output atom. -/
def outputAtomWord (factor coefficientWidth : ℕ) (atom : UnivariateSignAtom) :
    List Bool :=
  fixedNatBits 3 (signTag atom.sign) ++
    (List.ofFn (fun i : Fin (factor + 1) =>
      signedBits coefficientWidth (atom.polynomial.coeff i))).flatten

/-- The output word, padded to the clause, atom, degree, and coefficient caps. -/
def RealQEOutput.outputWord (output : RealQEOutput) (factor inputWidth : ℕ) :
    List Bool :=
  let width := (inputWidth + 1) * factor
  let emptyAtom := List.replicate (3 + (factor + 1) * (width + 1)) false
  (List.ofFn (fun i : Fin factor =>
    let clause := output[i.val]?
    clause.isSome :: (List.ofFn (fun j : Fin factor =>
      match clause.bind (fun c => c[j.val]?) with
      | none => false :: emptyAtom
      | some atom => true :: outputAtomWord factor width atom)).flatten)).flatten

private theorem length_flatten_ofFn {α : Type*} {n k : ℕ} (f : Fin n → List α)
    (h : ∀ i, (f i).length = k) : (List.ofFn f).flatten.length = n * k := by
  rw [List.length_flatten, List.map_ofFn, show List.length ∘ f = (fun _ => k) from funext h,
    List.ofFn_const, List.sum_replicate_nat]

private theorem length_formulaWord {atoms : ℕ} (f : SignFormula atoms) :
    (formulaWord f).length = f.size * (3 + (atoms.log2 + 1)) := by
  induction f with
  | truth b =>
    cases b <;> (simp [formulaWord, SignFormula.size, fixedNatBits]; omega)
  | atom i =>
    simp [formulaWord, SignFormula.size, fixedNatBits]
    omega
  | neg f ih =>
    simp [formulaWord, SignFormula.size, fixedNatBits, ih, Nat.add_mul]
    omega
  | conj f g hf hg =>
    simp [formulaWord, SignFormula.size, fixedNatBits, hf, hg, Nat.add_mul]
    omega
  | disj f g hf hg =>
    simp [formulaWord, SignFormula.size, fixedNatBits, hf, hg, Nat.add_mul]
    omega

end PolynomialSystems
