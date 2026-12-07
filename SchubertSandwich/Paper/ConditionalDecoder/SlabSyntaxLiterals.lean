import SchubertSandwich.Paper.ConditionalDecoder.OrderedSyntaxWords
import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddressRead

/-! # Static literal reads for Boolean syntax and relation tags -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

/-- The Boolean syntax is short and can be read at a bounded binary offset. -/
def slabBooleanLiteral (code : List Bool) (stride node bit : ℕ) : Bool :=
  code[node * stride + bit]?.getD false

/-- Invalid Boolean indices use the default bit without an unbounded unary conversion. -/
theorem slabBooleanLiteral_mem_FP {C N S B : List Bool → List Bool}
    (hc : C ∈ FP) (hn : N ∈ FP) (hs : S ∈ FP) (hb : B ∈ FP) :
    (fun x => [slabBooleanLiteral (C x) (Nat.fromBitsLE (S x)) (Nat.fromBitsLE (N x))
      (Nat.fromBitsLE (B x))]) ∈ FP := by
  have haddress := binaryAddressAdd_mem_FP (binaryAddressMul_mem_FP hn hs) hb
  have hread := getBit_mem_FP hc (UnaryFn.fromBitsLE_min haddress (UnaryFn.length hc))
  refine mem_FP_of_eq hread (fun x => ?_)
  simp only [slabBooleanLiteral, Nat.fromBitsLE_bits]
  congr 1
  by_cases h : Nat.fromBitsLE (N x) * Nat.fromBitsLE (S x) + Nat.fromBitsLE (B x) ≤ (C x).length
  · rw [min_eq_left h]
  · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h)), List.getElem?_eq_none le_rfl,
      List.getElem?_eq_none (Nat.le_of_lt (Nat.lt_of_not_ge h))]

/-- The bounded read of the preorder node word agrees with the elimination literal. -/
theorem slabBooleanLiteral_spec (F : RealQEFormula) (width node bit : ℕ)
    (hbit : bit < (F.shape 2 width).nodeStride) :
    slabBooleanLiteral ((PolynomialSystems.formulaWord) F.formula) (F.shape 2 width).nodeStride
      node bit =
      (F.addressBit 2 (.booleanNode node bit)).getD false := by
  have h := F.inputWord_booleanNode 2 width node bit hbit
  dsimp only at h
  rw [← List.getElem?_drop, F.inputWord_drop_dense] at h
  exact congrArg (fun x : Option Bool => x.getD false) h

end Sandwich
