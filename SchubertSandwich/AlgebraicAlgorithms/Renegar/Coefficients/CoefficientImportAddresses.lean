import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.CoefficientImportLayout

/-! # Exact literal addresses for the Renegar coefficient bank -/

namespace RelativizedClasses

open PolynomialSystems

private theorem renegarCoefficientCount_pos (shape : RealQEShape) :
    0 < shape.coefficientCount := by
  unfold RealQEShape.coefficientCount
  exact Nat.pow_pos (Nat.succ_pos _)

/-- Select the original atom of a flattened coefficient row. -/
def renegarRowAtom (shape : RealQEShape) (row : Fin (renegarCoefficientRows shape)) :
    Fin shape.atomCount :=
  ⟨row.val / shape.coefficientCount, Nat.div_lt_of_lt_mul (by
    have h := row.isLt
    change row.val < shape.atomCount * shape.coefficientCount at h
    rw [Nat.mul_comm] at h
    exact h)⟩

/-- Select the original dense monomial slot of a flattened coefficient row. -/
def renegarRowMonomial (shape : RealQEShape) (row : Fin (renegarCoefficientRows shape)) :
    Fin shape.coefficientCount :=
  ⟨row.val % shape.coefficientCount, Nat.mod_lt _ (renegarCoefficientCount_pos shape)⟩

/-- The atom coordinate of a flattened coefficient row recovers its atom index. -/
@[simp] theorem renegarRowAtom_at (shape : RealQEShape) (atom : Fin shape.atomCount)
    (monomial : Fin shape.coefficientCount) :
    renegarRowAtom shape (renegarCoefficientRow shape atom monomial) = atom :=
  Fin.ext (block_address_div atom monomial)

/-- The monomial coordinate of a flattened coefficient row recovers its monomial index. -/
@[simp] theorem renegarRowMonomial_at (shape : RealQEShape) (atom : Fin shape.atomCount)
    (monomial : Fin shape.coefficientCount) :
    renegarRowMonomial shape (renegarCoefficientRow shape atom monomial) = monomial :=
  Fin.ext (block_address_mod atom monomial)

/-- The integer at one flattened dense coefficient row. -/
def renegarCoefficientValue (formula : RealQEFormula) (degree width : ℕ)
    (row : Fin (renegarCoefficientRows (formula.shape degree width))) : ℤ :=
  formula.denseCoefficient degree (renegarRowAtom (formula.shape degree width) row)
    (renegarRowMonomial (formula.shape degree width) row).val

/-- Every coefficient's magnitude fits the input part of its signed word. -/
theorem renegarCoefficientValue_fit (formula : RealQEFormula) (degree width : ℕ)
    (fits : formula.Fits degree width) (row : Fin (renegarCoefficientRows (formula.shape
      degree width))) :
    (renegarCoefficientValue formula degree width row).natAbs < 2 ^ width := by
  let value := renegarCoefficientValue formula degree width row
  have length : integerMagnitudeWidth value ≤ width := by
    unfold value renegarCoefficientValue RealQEFormula.denseCoefficient
    exact fits.2 _ _
  exact (Nat.lt_log2_self (n := value.natAbs)).trans_le
    (Nat.pow_le_pow_right (by decide) length)

/-- Every source register reads the corresponding list bit, with zero beyond the tape. -/
theorem renegarSource_contents (formula : RealQEFormula) (degree width address : ℕ) :
    (bitSource (formula.shape degree width).literalLength).contents
      (renegarLiteralBits formula degree width) 0 address =
      ((formula.inputWord degree width)[address]?).getD false := by
  by_cases inside : address < (formula.shape degree width).literalLength
  · exact bitSource_contents _ ⟨address, inside⟩
  · have out : (formula.inputWord degree width).length ≤ address := by
      rw [formula.inputWord_length_literalLength]
      exact Nat.le_of_not_gt inside
    rw [List.getElem?_eq_none out]
    change (if h : address < (formula.shape degree width).literalLength then
      renegarLiteralBits formula degree width ⟨address, h⟩ else false) = false
    exact dite_eq_right inside

/-- The chosen leaf address is exactly the sign or magnitude bit of its dense coefficient. -/
theorem renegarSource_coefficient (formula : RealQEFormula) (degree width : ℕ)
    (row : Fin (renegarCoefficientRows (formula.shape degree width))) (bit : ℕ)
    (inside : bit < (formula.shape degree width).coefficientStride) :
    (bitSource (formula.shape degree width).literalLength).contents
      (renegarLiteralBits formula degree width) 0
        (renegarImportCoefficientAddress (formula.shape degree width) row.val bit) =
      signedCoefficientBit (renegarCoefficientValue formula degree width row) bit := by
  let shape := formula.shape degree width
  let atom := renegarRowAtom shape row
  let monomial := renegarRowMonomial shape row
  have exactBit := formula.inputWord_coefficient degree width atom monomial bit inside
  rw [renegarSource_contents]
  let offset := atom.val * shape.atomStride + (3 + monomial.val * shape.coefficientStride + bit)
  change ((formula.inputWord degree width)[offset]?).getD false =
    signedCoefficientBit (renegarCoefficientValue formula degree width row) bit
  dsimp only [offset]
  rw [exactBit]
  rfl

/-- The input layout of a single modular conversion block. -/
def renegarCoefficientBlock (formula : RealQEFormula) (degree width q : ℕ)
    (row : Fin (renegarCoefficientRows (formula.shape degree width))) : Fin (2 ^ q + 1) → Bool :=
  let value := renegarCoefficientValue formula degree width row
  signedInputBits (decide (value < 0)) (fun i => value.natAbs.testBit i.val)

/-- The conversion block reads the specified signed bits at every index. -/
theorem renegarCoefficientBlock_at (formula : RealQEFormula) (degree width q : ℕ)
    (row : Fin (renegarCoefficientRows (formula.shape degree width))) (bit : Fin (2 ^ q + 1)) :
    renegarCoefficientBlock formula degree width q row bit =
      signedCoefficientBit (renegarCoefficientValue formula degree width row) bit.val := by
  rcases bit with ⟨i, bound⟩
  cases i with
  | zero => rfl
  | succ i => simp [renegarCoefficientBlock, signedInputBits, signedCoefficientBit]

end RelativizedClasses
