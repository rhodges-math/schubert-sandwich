import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddressSyntax

/-! # The shape-based literal bit reader -/

namespace PolynomialSystems

local notation "signCode" => PolynomialSystems.signTag

/-- Consume the fields of one relation, coefficient or Boolean node. -/
def RealQEFormula.addressBit (input : RealQEFormula) (degree : ℕ) :
    RealQELiteralAddress → Option Bool
  | .relation i bit =>
    if h : i < input.atomCount then some ((signCode (input.sign ⟨i, h⟩)).testBit bit) else none
  | .coefficient i slot bit =>
    if h : i < input.atomCount then
      some (signedCoefficientBit (input.denseCoefficient degree ⟨i, h⟩ slot) bit)
    else none
  | .booleanNode node bit =>
    (input.formula.prefixNodeAt node).map (fun fields => prefixNodeBit fields bit)

/-- Read one literal bit by computing its fields from the compact shape first. -/
def RealQEFormula.indexedInputBit (input : RealQEFormula) (degree width address : ℕ) :
    Option Bool :=
  ((input.shape degree width).literalAddress address).bind (input.addressBit degree)

/-- Indexed reads agree with the literal tape, including addresses beyond its length. -/
theorem RealQEFormula.inputWord_getElem?_eq_indexed (input : RealQEFormula)
    (degree width address : ℕ) :
    (input.inputWord degree width)[address]? = input.indexedInputBit degree width address := by
  let s := input.shape degree width
  change _ = (s.literalAddress address).bind (input.addressBit degree)
  unfold RealQEShape.literalAddress
  by_cases hdense : address < s.denseLength
  · rw [ite_eq_left hdense]
    let offset := address % s.atomStride
    have hatom : address / s.atomStride < input.atomCount :=
      Nat.div_lt_of_lt_mul (show address < s.atomStride * input.atomCount from
        by simpa only [Nat.mul_comm] using
          (show address < input.atomCount * s.atomStride from hdense))
    let i : Fin input.atomCount := ⟨address / s.atomStride, hatom⟩
    have haddr : i.val * s.atomStride + offset = address := Nat.div_add_mod' _ _
    by_cases htag : offset < 3
    · rw [ite_eq_left htag]
      simp only [Option.bind_some, RealQEFormula.addressBit, dite_eq_left hatom]
      have h := input.inputWord_relation degree width i offset htag
      rw [haddr] at h
      exact h
    · rw [ite_eq_right htag]
      simp only [Option.bind_some, RealQEFormula.addressBit, dite_eq_left hatom]
      have hpos : 0 < s.atomStride := by unfold RealQEShape.atomStride; omega
      have hoffset : offset < s.atomStride := Nat.mod_lt _ hpos
      have hwithin : offset - 3 < s.coefficientCount * s.coefficientStride := by
        have hstride : s.atomStride = 3 + s.coefficientCount * s.coefficientStride := rfl
        omega
      have hslot : (offset - 3) / s.coefficientStride < s.coefficientCount :=
        Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hwithin)
      let j : Fin s.coefficientCount := ⟨(offset - 3) / s.coefficientStride, hslot⟩
      let bit := (offset - 3) % s.coefficientStride
      have hbit : bit < s.coefficientStride := Nat.mod_lt _ (Nat.succ_pos _)
      have hlocal : 3 + j.val * s.coefficientStride + bit = offset := by
        rw [Nat.add_assoc]
        change 3 + ((offset - 3) / s.coefficientStride * s.coefficientStride + bit) = offset
        rw [show (offset - 3) / s.coefficientStride * s.coefficientStride + bit = offset - 3 from
          Nat.div_add_mod' _ _]
        omega
      have h := input.inputWord_coefficient degree width i j bit hbit
      dsimp only at h
      rw [hlocal, haddr] at h
      exact h
  · rw [ite_eq_right hdense]
    by_cases haddress : address < s.literalLength
    · rw [ite_eq_left haddress]
      simp only [Option.bind_some, RealQEFormula.addressBit]
      let offset := address - s.denseLength
      let node := offset / s.nodeStride
      let bit := offset % s.nodeStride
      have hpos : 0 < s.nodeStride := by unfold RealQEShape.nodeStride; omega
      have hbit : bit < s.nodeStride := Nat.mod_lt _ hpos
      have haddr : s.denseLength + (node * s.nodeStride + bit) = address := by
        rw [show node * s.nodeStride + bit = offset from Nat.div_add_mod' _ _]
        dsimp only [offset]
        omega
      have h := input.inputWord_booleanNode degree width node bit hbit
      dsimp only at h
      rw [haddr] at h
      exact h
    · rw [ite_eq_right haddress, Option.bind_none]
      apply List.getElem?_eq_none
      rw [input.inputWord_length_literalLength]
      exact Nat.le_of_not_gt haddress

end PolynomialSystems
