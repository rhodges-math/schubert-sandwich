import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddress

/-! # Indexed reads of prefix Boolean syntax -/

namespace PolynomialSystems

local notation "bitsOf" => PolynomialSystems.fixedNatBits
local notation "boolWord" => PolynomialSystems.formulaWord

/-- The tag and atom index at a preorder node, read by descending into one subtree. -/
def SignFormula.prefixNodeAt {atoms : ℕ} : SignFormula atoms → ℕ → Option (ℕ × ℕ)
  | .truth v, 0 => some ((if v then 1 else 0), 0)
  | .truth _, _ + 1 => none
  | .atom i, 0 => some (2, i.val)
  | .atom _, _ + 1 => none
  | .neg _, 0 => some (3, 0)
  | .neg body, k + 1 => body.prefixNodeAt k
  | .conj _ _, 0 => some (4, 0)
  | .conj left right, k + 1 =>
    if k < left.size then left.prefixNodeAt k else right.prefixNodeAt (k - left.size)
  | .disj _ _, 0 => some (5, 0)
  | .disj left right, k + 1 =>
    if k < left.size then left.prefixNodeAt k else right.prefixNodeAt (k - left.size)

private def prefixNodes {atoms : ℕ} : SignFormula atoms → List (ℕ × ℕ)
  | .truth v => [((if v then 1 else 0), 0)]
  | .atom i => [(2, i.val)]
  | .neg body => (3, 0) :: prefixNodes body
  | .conj left right => (4, 0) :: (prefixNodes left ++ prefixNodes right)
  | .disj left right => (5, 0) :: (prefixNodes left ++ prefixNodes right)

private theorem length_prefixNodes {atoms : ℕ} (formula : SignFormula atoms) :
    (prefixNodes formula).length = formula.size := by
  induction formula <;> simp_all [prefixNodes, SignFormula.size]

private theorem getElem?_prefixNodes {atoms : ℕ} (formula : SignFormula atoms) (index : ℕ) :
    (prefixNodes formula)[index]? = formula.prefixNodeAt index := by
  induction formula generalizing index with
  | truth v => cases index <;> rfl
  | atom i => cases index <;> rfl
  | neg body ih =>
    cases index with
    | zero => rfl
    | succ k => exact ih k
  | conj left right ihLeft ihRight | disj left right ihLeft ihRight =>
    cases index with
    | zero => rfl
    | succ k =>
      simp only [prefixNodes, List.getElem?_cons_succ, SignFormula.prefixNodeAt]
      by_cases h : k < left.size
      · rw [ite_eq_left h, List.getElem?_append_left (by rwa [length_prefixNodes]), ihLeft]
      · rw [ite_eq_right h, List.getElem?_append_right (by rw [length_prefixNodes]; omega),
          length_prefixNodes, ihRight]

/-- A node's relation-independent syntax tag and fixed-width atom index. -/
def prefixNodeBit (node : ℕ × ℕ) (bit : ℕ) : Bool :=
  if bit < 3 then node.1.testBit bit else node.2.testBit (bit - 3)

private def prefixNodeWord (atoms : ℕ) (node : ℕ × ℕ) : List Bool :=
  bitsOf 3 node.1 ++ bitsOf (atoms.log2 + 1) node.2

private theorem prefixNodeWord_length (atoms : ℕ) (node : ℕ × ℕ) :
    (prefixNodeWord atoms node).length = 3 + (atoms.log2 + 1) := by
  simp only [prefixNodeWord, List.length_append, qeFixedBits_eq, List.length_ofFn]

private theorem prefixNodeWord_bit (atoms : ℕ) (node : ℕ × ℕ) (bit : ℕ)
    (hbit : bit < 3 + (atoms.log2 + 1)) :
    (prefixNodeWord atoms node)[bit]? = some (prefixNodeBit node bit) := by
  have htag : (bitsOf 3 node.1).length = 3 := by simp only [qeFixedBits_eq, List.length_ofFn]
  by_cases h : bit < 3
  · have hi : bit < (bitsOf 3 node.1).length := by rwa [htag]
    rw [prefixNodeWord, List.getElem?_append_left hi, qeFixedBits_bit _ _ _ h,
      prefixNodeBit, ite_eq_left h]
  · have hge : (bitsOf 3 node.1).length ≤ bit := by rw [htag]; omega
    have hi : bit - 3 < atoms.log2 + 1 := by omega
    rw [prefixNodeWord, List.getElem?_append_right hge, htag, qeFixedBits_bit _ _ _ hi,
      prefixNodeBit, ite_eq_right h]

private theorem formulaWord_eq_prefixNodes {atoms : ℕ} (formula : SignFormula atoms) :
    boolWord formula = (prefixNodes formula).flatMap (prefixNodeWord atoms) := by
  induction formula with
  | truth v => simp [qeFormulaWord_truth, prefixNodes, prefixNodeWord]
  | atom i => simp [qeFormulaWord_atom, prefixNodes, prefixNodeWord]
  | neg body ih => simp [qeFormulaWord_neg, prefixNodes, prefixNodeWord, ih]
  | conj left right ihLeft ihRight =>
    simp [qeFormulaWord_conj, prefixNodes, prefixNodeWord, ihLeft, ihRight, List.append_assoc]
  | disj left right ihLeft ihRight =>
    simp [qeFormulaWord_disj, prefixNodes, prefixNodeWord, ihLeft, ihRight, List.append_assoc]

/-- A single syntax bit is read by its preorder node and its offset in that node. -/
theorem RealQEFormula.inputWord_booleanNode (input : RealQEFormula) (degree width node bit : ℕ)
    (hbit : bit < (input.shape degree width).nodeStride) :
    let s := input.shape degree width
    (input.inputWord degree width)[s.denseLength + (node * s.nodeStride + bit)]? =
      (input.formula.prefixNodeAt node).map (fun data => prefixNodeBit data bit) := by
  dsimp only
  rw [← List.getElem?_drop, input.inputWord_drop_dense, formulaWord_eq_prefixNodes]
  have h := qe_getElem?_flatMap_stride (prefixNodes input.formula) (prefixNodeWord input.atomCount)
    (input.shape degree width).nodeStride (prefixNodeWord_length input.atomCount) node bit hbit
  rw [h, getElem?_prefixNodes]
  cases hnode : input.formula.prefixNodeAt node with
  | none => rfl
  | some data =>
    exact prefixNodeWord_bit input.atomCount data bit hbit

end PolynomialSystems
