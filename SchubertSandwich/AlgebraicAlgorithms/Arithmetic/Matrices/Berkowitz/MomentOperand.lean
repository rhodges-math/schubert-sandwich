import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.MomentWire

/-! # Packing the bits of one operand block for a Berkowitz moment -/

namespace PolynomialSystems.Berkowitz

open RelativizedClasses

private def matrixCoordinates {q : ℕ} (wire : Fin (matrixBitWidth q)) :
    Fin (2 ^ q) × Fin (2 ^ q) × Fin (2 ^ q) := by
  let n := 2 ^ q
  let c := wire.val / n
  have hn : 0 < n := Nat.two_pow_pos _
  have hc : c < n * n := (Nat.div_lt_iff_lt_mul hn).mpr wire.isLt
  exact (⟨c / n, (Nat.div_lt_iff_lt_mul hn).mpr hc⟩, ⟨c % n, Nat.mod_lt _ hn⟩,
    ⟨wire.val % n, Nat.mod_lt _ hn⟩)

/-- Route the indicated low matrix operand or supply the high identity operand. -/
def matrixOperandGate (q : ℕ) (gate : Fin (2 ^ q) → Fin (2 ^ q) → Fin (2 ^ q) → AddressedGate)
    (wire : ℕ) : AddressedGate :=
  let W := matrixBitWidth q
  if wire < 2 * W then
    let w : Fin W := ⟨wire % W, Nat.mod_lt _ (matrixBitWidth_pos q)⟩
    let p := matrixCoordinates w
    if wire < W then gate p.1 p.2.1 p.2.2
    else .constant (matrixWordBits (1 : MatrixWord q) w)
  else .constant false

/-- The literal prefix receives the factor in one register block and the
identity in the other. -/
theorem matrixOperandGate_eval {q : ℕ} (A : MatrixWord q) (read : ℕ → Bool)
    (gate : Fin (2 ^ q) → Fin (2 ^ q) → Fin (2 ^ q) → AddressedGate)
    (hGate : ∀ i j b, (gate i j b).eval read = modularBit (A i j) b) (wire : ℕ) :
    (matrixOperandGate q gate wire).eval read =
    (flatMatrixProduct q).contents
      (binaryBitInputs (s := flatMatrixProduct q) rfl
        (matrixWordBits A) (matrixWordBits (1 : MatrixWord q))) 0 wire := by
  let W := matrixBitWidth q
  by_cases h : wire < 2 * W
  · rw [matrixOperandGate, ite_eq_left h, LayerSchedule.contents, dite_eq_left h]
    change _ = carryInputs (matrixWordBits A)
      (matrixWordBits (1 : MatrixWord q)) ⟨wire, h⟩
    rw [carryInputs]
    by_cases hw : wire < W
    · rw [ite_eq_left hw, dite_eq_left hw]
      let j : Fin W := ⟨wire, hw⟩
      have hj : (⟨wire % W, Nat.mod_lt _ (matrixBitWidth_pos q)⟩ : Fin W) = j :=
        Fin.ext (Nat.mod_eq_of_lt hw)
      rw [hj]
      let p := matrixCoordinates j
      exact hGate p.1 p.2.1 p.2.2
    · rw [ite_eq_right hw, dite_eq_right hw, AddressedGate.eval]
      have hMod : wire % W = wire - W := by
        have hw' := le_of_not_gt hw
        rw [Nat.mod_eq_sub_mod hw', Nat.mod_eq_of_lt (by omega : wire - W < W)]
      apply congrArg (matrixWordBits (1 : MatrixWord q))
      exact Fin.ext hMod
  · rw [matrixOperandGate, ite_eq_right h, LayerSchedule.contents, dite_eq_right h,
    AddressedGate.eval]

/-- Route the chosen row, tail, column or identity factor of one moment. -/
abbrev indexedMomentOperandGate (q n r k factor wire : ℕ) : AddressedGate :=
  matrixOperandGate q (momentFactorBitGate q n r k factor) wire

/-- Each operand gate supplies the bit of the padded moment factor paired with the identity
matrix. -/
theorem indexedMomentOperandGate_eval {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q)
    (r : Fin n) (k factor wire : ℕ) :
    (indexedMomentOperandGate q n r.val k factor wire).eval
      ((bitSource (matrixBitWidth q)).contents (matrixWordBits A) 0) =
    (flatMatrixProduct q).contents
      (binaryBitInputs (s := flatMatrixProduct q) rfl
        (matrixWordBits (indexedMomentFactors A hn r k factor)) (matrixWordBits (1 : MatrixWord
          q))) 0 wire :=
  matrixOperandGate_eval _ _ _ (momentFactorBitGate_eval A hn r k factor) wire

end PolynomialSystems.Berkowitz
