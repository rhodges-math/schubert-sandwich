import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddressRead

/-! # The recovered literal fields always lie in their addressed blocks -/

namespace PolynomialSystems

/-- Each successful dense or syntax lookup supplies all verified finite offsets. -/
def RealQELiteralAddress.Fits (s : RealQEShape) : RealQELiteralAddress → Prop
  | .relation i bit => i < s.atomCount ∧ bit < 3
  | .coefficient i slot bit =>
      i < s.atomCount ∧ slot < s.coefficientCount ∧ bit < s.coefficientStride
  | .booleanNode node bit => node < s.formulaSize ∧ bit < s.nodeStride

/-- Address decoding is bounded by the dense stride and the syntax budget. -/
theorem RealQEShape.literalAddress_fits (s : RealQEShape) (index : ℕ) {a : RealQELiteralAddress}
    (h : s.literalAddress index = some a) : a.Fits s := by
  unfold RealQEShape.literalAddress at h
  by_cases hd : index < s.denseLength
  · rw [ite_eq_left hd] at h
    dsimp only at h
    have hi : index / s.atomStride < s.atomCount :=
      Nat.div_lt_of_lt_mul (by simpa only [RealQEShape.denseLength, Nat.mul_comm] using hd)
    by_cases ht : index % s.atomStride < 3
    · rw [ite_eq_left ht, Option.some.injEq] at h
      subst a
      exact ⟨hi, ht⟩
    · rw [ite_eq_right ht, Option.some.injEq] at h
      subst a
      have hstride : 0 < s.atomStride := by unfold RealQEShape.atomStride; omega
      have hrest := Nat.mod_lt index hstride
      have hwidth : index % s.atomStride - 3 < s.coefficientCount * s.coefficientStride := by
        have h := show s.atomStride = 3 + s.coefficientCount * s.coefficientStride from rfl
        omega
      exact ⟨hi, Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hwidth),
        Nat.mod_lt _ (Nat.succ_pos _)⟩
  · rw [ite_eq_right hd] at h
    by_cases hl : index < s.literalLength
    · rw [ite_eq_left hl, Option.some.injEq] at h
      subst a
      have hnode : 0 < s.nodeStride := by unfold RealQEShape.nodeStride; omega
      have hwithin : index - s.denseLength < s.formulaSize * s.nodeStride := by
        unfold RealQEShape.literalLength at hl
        omega
      exact ⟨Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hwithin), Nat.mod_lt _ hnode⟩
    · simp [hl] at h

end PolynomialSystems
