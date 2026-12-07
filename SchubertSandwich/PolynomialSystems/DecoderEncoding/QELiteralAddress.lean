import SchubertSandwich.PolynomialSystems.RenegarEncoding
import Mathlib.Data.List.OfFn

/-! # Addressing quantifier-elimination input words -/

namespace PolynomialSystems

local notation "bitsOf" => PolynomialSystems.fixedNatBits
local notation "coeffBits" => PolynomialSystems.signedBits
local notation "signCode" => PolynomialSystems.signTag
local notation "monomialAt" => PolynomialSystems.denseMonomial
local notation "boolWord" => PolynomialSystems.formulaWord

/-- The fixed-width word lists the indexed bits in increasing order. -/
theorem qeFixedBits_eq (width value : ℕ) :
    bitsOf width value = List.ofFn (fun i : Fin width => value.testBit i) := rfl

/-- A bit of a fixed-width word is the corresponding bit of its value. -/
theorem qeFixedBits_bit (width value bit : ℕ) (hbit : bit < width) :
    (bitsOf width value)[bit]? = some (value.testBit bit) := by
  rw [qeFixedBits_eq, List.getElem?_ofFn, dite_eq_left hbit]

/-- The first bit records the sign and the rest record the magnitude. -/
theorem qeSignedBits_eq (width : ℕ) (value : ℤ) :
    coeffBits width value = decide (value < 0) :: bitsOf width value.natAbs := rfl

/-- A truth constant takes one formula node. -/
theorem qeFormulaWord_truth {atoms : ℕ} (value : Bool) :
    boolWord (SignFormula.truth (atoms := atoms) value) =
      bitsOf 3 (if value then 1 else 0) ++ bitsOf (atoms.log2 + 1) 0 := by
  cases value <;> rfl

/-- An atom node stores its index after the atom tag. -/
theorem qeFormulaWord_atom {atoms : ℕ} (i : Fin atoms) :
    boolWord (.atom i) = bitsOf 3 2 ++ bitsOf (atoms.log2 + 1) i.val := rfl

/-- A negation tag precedes the code of its operand. -/
theorem qeFormulaWord_neg {atoms : ℕ} (body : SignFormula atoms) :
    boolWord (.neg body) = bitsOf 3 3 ++ bitsOf (atoms.log2 + 1) 0 ++ boolWord body := rfl

/-- The conjunction tag precedes the two operand words. -/
theorem qeFormulaWord_conj {atoms : ℕ} (left right : SignFormula atoms) :
    boolWord (.conj left right) =
      bitsOf 3 4 ++ bitsOf (atoms.log2 + 1) 0 ++ boolWord left ++ boolWord right := rfl

/-- The disjunction tag precedes the two operand words. -/
theorem qeFormulaWord_disj {atoms : ℕ} (left right : SignFormula atoms) :
    boolWord (.disj left right) =
      bitsOf 3 5 ++ bitsOf (atoms.log2 + 1) 0 ++ boolWord left ++ boolWord right := rfl

/-- The number of coefficient slots in each dense atom block. -/
def RealQEShape.coefficientCount (s : RealQEShape) : ℕ :=
  (s.degreeBound + 1) ^ (quantifiedVariableCount s.blocks + 1)

/-- One sign bit and a fixed number of magnitude bits per coefficient. -/
def RealQEShape.coefficientStride (s : RealQEShape) : ℕ := s.coefficientWidth + 1

/-- Three relation bits followed by the coefficient slots. -/
def RealQEShape.atomStride (s : RealQEShape) : ℕ := 3 + s.coefficientCount * s.coefficientStride

/-- The dense coefficient prefix, including all relation tags. -/
def RealQEShape.denseLength (s : RealQEShape) : ℕ := s.atomCount * s.atomStride

/-- The three-bit syntax tag and the fixed-width atom index at every Boolean node. -/
def RealQEShape.nodeStride (s : RealQEShape) : ℕ := 3 + (s.atomCount.log2 + 1)

/-- The complete literal tape length computed from the shape. -/
def RealQEShape.literalLength (s : RealQEShape) : ℕ := s.denseLength + s.formulaSize * s.nodeStride

/-- Fields of an address in the dense part or the prefix Boolean syntax. -/
inductive RealQELiteralAddress
  | relation (atom bit : ℕ)
  | coefficient (atom slot bit : ℕ)
  | booleanNode (node bit : ℕ)
  deriving DecidableEq

/-- Decode a literal address from the shape by quotient and remainder. -/
def RealQEShape.literalAddress (s : RealQEShape) (address : ℕ) : Option RealQELiteralAddress :=
  if address < s.denseLength then
    let atom := address / s.atomStride
    let offset := address % s.atomStride
    if offset < 3 then some (.relation atom offset)
    else some (.coefficient atom ((offset - 3) / s.coefficientStride)
      ((offset - 3) % s.coefficientStride))
  else if address < s.literalLength then
    let offset := address - s.denseLength
    some (.booleanNode (offset / s.nodeStride) (offset % s.nodeStride))
  else none

/-- An equal-width concatenation is read at one block and one in-block offset. -/
theorem qe_getElem?_flatMap_stride {α β : Type*} (xs : List α) (word : α → List β)
    (stride : ℕ) (hword : ∀ x, (word x).length = stride)
    (block offset : ℕ) (hoffset : offset < stride) :
    (xs.flatMap word)[block * stride + offset]? =
      xs[block]?.bind (fun x => (word x)[offset]?) := by
  induction xs generalizing block with
  | nil => simp
  | cons x xs ih =>
    cases block with
    | zero =>
      have hleft := (hword x).symm ▸ hoffset
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_append_left hleft,
        List.getElem?_cons_zero, Option.bind_some]
    | succ block =>
      have hright : (word x).length ≤ block.succ * stride + offset := by
        rw [hword, Nat.succ_mul]
        omega
      have hsub : block.succ * stride + offset - (word x).length = block * stride + offset := by
        rw [hword, Nat.succ_mul]
        omega
      rw [List.flatMap_cons, List.getElem?_append_right hright, hsub, List.getElem?_cons_succ]
      exact ih block

private theorem flatten_ofFn_length {α : Type*} {count stride : ℕ}
    (f : Fin count → List α) (h : ∀ i, (f i).length = stride) :
    (List.ofFn f).flatten.length = count * stride := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, h, ih]
    · rw [Nat.succ_mul, Nat.add_comm]
    · exact fun i => h i.succ

/-- Read a fixed-width block at its slot and bit offset. -/
theorem flatten_ofFn_cell {α : Type*} {count stride : ℕ}
    (f : Fin count → List α) (h : ∀ i, (f i).length = stride)
    (i : Fin count) (offset : ℕ) (hoffset : offset < stride) :
    (List.ofFn f).flatten[i.val * stride + offset]? = (f i)[offset]? := by
  have hw : ∀ j : Fin count, (f j).length = stride := h
  have h :=
    qe_getElem?_flatMap_stride (List.ofFn (fun j : Fin count => j)) f stride hw i.val offset hoffset
  have hi : i.val < (List.ofFn (fun j : Fin count => j)).length := by
    simpa only [List.length_ofFn] using i.isLt
  simpa only [List.flatMap_def, List.map_ofFn, Function.comp_def,
    List.getElem?_eq_getElem hi, List.getElem_ofFn, Option.bind_some] using h

private theorem slotOffset_lt {count stride : ℕ} (i : Fin count) (offset : ℕ)
    (hoffset : offset < stride) : i.val * stride + offset < count * stride := by
  calc
    i.val * stride + offset < (i.val + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ count * stride := Nat.mul_le_mul_right _ i.isLt

private def denseAtom (input : RealQEFormula) (degree width : ℕ) (i : Fin input.atomCount) :
    List Bool :=
  let vars := quantifiedVariableCount input.blocks + 1
  let radix := degree + 1
  bitsOf 3 (signCode (input.sign i)) ++
    (List.ofFn (fun j : Fin (radix ^ vars) =>
      coeffBits width ((input.polynomial i).coeff (monomialAt vars radix j)))).flatten

private theorem denseAtom_length (input : RealQEFormula) (degree width : ℕ)
    (i : Fin input.atomCount) : (denseAtom input degree width i).length =
      (input.shape degree width).atomStride := by
  unfold denseAtom
  dsimp only
  rw [List.length_append, flatten_ofFn_length (stride := width + 1)]
  · simp only [qeFixedBits_eq, List.length_ofFn, RealQEShape.atomStride,
    RealQEShape.coefficientCount,
      RealQEShape.coefficientStride, RealQEFormula.shape]
  · intro j
    simp only [qeSignedBits_eq, qeFixedBits_eq, List.length_cons, List.length_ofFn]

/-- The literal tape separates the dense atom prefix from the Boolean syntax. -/
theorem RealQEFormula.inputWord_eq_dense_append (input : RealQEFormula) (degree width : ℕ) :
    input.inputWord degree width =
      (List.ofFn (denseAtom input degree width)).flatten ++ boolWord input.formula := rfl

private theorem boolWord_length {atoms : ℕ} (formula : SignFormula atoms) :
    (boolWord formula).length = formula.size * (3 + (atoms.log2 + 1)) := by
  induction formula with
  | truth value =>
    simp [qeFormulaWord_truth, qeFixedBits_eq, SignFormula.size]
    omega
  | atom index =>
    simp [qeFormulaWord_atom, qeFixedBits_eq, SignFormula.size]
    omega
  | neg body ih =>
    simp only [qeFormulaWord_neg, qeFixedBits_eq, List.length_append, List.length_ofFn,
      SignFormula.size, Nat.add_mul, Nat.one_mul, ih]
    omega
  | conj left right ihLeft ihRight =>
    simp only [qeFormulaWord_conj, qeFixedBits_eq, List.length_append, List.length_ofFn,
      SignFormula.size, Nat.add_mul, Nat.one_mul, ihLeft, ihRight]
    omega
  | disj left right ihLeft ihRight =>
    simp only [qeFormulaWord_disj, qeFixedBits_eq, List.length_append, List.length_ofFn,
      SignFormula.size, Nat.add_mul, Nat.one_mul, ihLeft, ihRight]
    omega

/-- The dense slots and prefix Boolean nodes give the literal tape's exact length. -/
theorem RealQEFormula.inputWord_length_literalLength (input : RealQEFormula) (degree width : ℕ) :
    (input.inputWord degree width).length = (input.shape degree width).literalLength := by
  rw [input.inputWord_eq_dense_append]
  simp only [List.length_append, flatten_ofFn_length _ (denseAtom_length input degree width),
    boolWord_length, RealQEShape.literalLength, RealQEShape.denseLength,
    RealQEShape.nodeStride, RealQEFormula.shape]

/-- The Boolean syntax word is the suffix after exactly the dense atom blocks. -/
theorem RealQEFormula.inputWord_drop_dense (input : RealQEFormula) (degree width : ℕ) :
    (input.inputWord degree width).drop (input.shape degree width).denseLength =
      boolWord input.formula := by
  rw [input.inputWord_eq_dense_append, List.drop_left']
  exact flatten_ofFn_length _ (denseAtom_length input degree width)

private theorem denseCell (input : RealQEFormula) (degree width : ℕ)
    (i : Fin input.atomCount) (offset : ℕ)
    (hoffset : offset < (input.shape degree width).atomStride) :
    (input.inputWord degree width)[i.val * (input.shape degree width).atomStride + offset]? =
      (denseAtom input degree width i)[offset]? := by
  have hsize := flatten_ofFn_length _ (denseAtom_length input degree width)
  have hi := slotOffset_lt i offset hoffset
  rw [input.inputWord_eq_dense_append, List.getElem?_append_left (hsize ▸ hi)]
  exact flatten_ofFn_cell _ (denseAtom_length input degree width) i offset hoffset

/-- The sign relation of an indexed atom occupies its three leading bits. -/
theorem RealQEFormula.inputWord_relation (input : RealQEFormula) (degree width : ℕ)
    (i : Fin input.atomCount) (bit : ℕ) (hbit : bit < 3) :
    (input.inputWord degree width)[i.val * (input.shape degree width).atomStride + bit]? =
      some ((signCode (input.sign i)).testBit bit) := by
  have hb : bit < (input.shape degree width).atomStride := by
    unfold RealQEShape.atomStride
    omega
  have htag : bit < (bitsOf 3 (signCode (input.sign i))).length := by
    simpa only [qeFixedBits_eq, List.length_ofFn] using hbit
  rw [denseCell input degree width i bit hb, denseAtom, List.getElem?_append_left htag,
    qeFixedBits_bit _ _ _ hbit]

/-- The integer coefficient at a dense monomial index. -/
def RealQEFormula.denseCoefficient (input : RealQEFormula) (degree : ℕ)
    (i : Fin input.atomCount) (slot : ℕ) : ℤ :=
  (input.polynomial i).coeff
    (monomialAt (quantifiedVariableCount input.blocks + 1) (degree + 1) slot)

/-- A coefficient's sign bit, followed by little-endian magnitude bits. -/
def signedCoefficientBit (value : ℤ) : ℕ → Bool
  | 0 => decide (value < 0)
  | j + 1 => value.natAbs.testBit j

/-- A dense coefficient slot is indexed by its atom, its monomial and its bit. -/
theorem RealQEFormula.inputWord_coefficient (input : RealQEFormula) (degree width : ℕ)
    (i : Fin input.atomCount) (j : Fin (input.shape degree width).coefficientCount)
    (bit : ℕ) (hbit : bit < (input.shape degree width).coefficientStride) :
    let s := input.shape degree width
    (input.inputWord degree width)[i.val * s.atomStride + (3 + j.val * s.coefficientStride
      + bit)]? =
      some (signedCoefficientBit (input.denseCoefficient degree i j.val) bit) := by
  dsimp only
  let s := input.shape degree width
  have hslot : j.val * s.coefficientStride + bit < s.coefficientCount * s.coefficientStride :=
    slotOffset_lt j bit hbit
  have hoff : 3 + j.val * s.coefficientStride + bit < s.atomStride := by
    unfold RealQEShape.atomStride
    omega
  rw [denseCell input degree width i _ hoff, denseAtom]
  have htag : (bitsOf 3 (signCode (input.sign i))).length = 3 := by
    simp only [qeFixedBits_eq, List.length_ofFn]
  rw [List.getElem?_append_right (by rw [htag]; omega), htag,
    show 3 + j.val * s.coefficientStride + bit - 3 = j.val * s.coefficientStride + bit by omega]
  have hlength (k : Fin s.coefficientCount) :
      (coeffBits width (input.denseCoefficient degree i k.val)).length = s.coefficientStride := by
    simp only [qeSignedBits_eq, qeFixedBits_eq, List.length_cons, List.length_ofFn,
      RealQEShape.coefficientStride, RealQEFormula.shape, s]
  change (List.ofFn (fun k : Fin s.coefficientCount =>
    coeffBits width (input.denseCoefficient degree i k.val))).flatten[j.val * s.coefficientStride
      + bit]? =
      _
  rw [flatten_ofFn_cell _ hlength j bit hbit]
  cases bit with
  | zero => rfl
  | succ bit =>
    have hindex : bit < width := by
      have : bit.succ < width + 1 := hbit
      omega
    rw [qeSignedBits_eq, List.getElem?_cons_succ, qeFixedBits_bit _ _ _ hindex]
    rfl

end PolynomialSystems
