import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds

/-! # Bounds on clause slots, atom slots, and final coefficient widths -/

namespace PolynomialSystems

open WithinExponent

/-- The clause and atom counts fit the same exponential slot envelope. -/
theorem outputSlotBounds {m d L E : ℕ} (hm : WithinExponent L m) (hd : WithinExponent L d)
    (hL : L ≤ E) (hE : 3 ≤ E) :
    let C := 2 * (m * (d + 1) * d) + 2
    WithinExponent (8 * E) C ∧ WithinExponent (8 * E) (C * (m * (d + 1))) := by
  let hTwo : WithinExponent 1 2 := le_rfl
  have hAtom := hm.mul hd.succ
  have hClause := (hTwo.mul (hAtom.mul hd)).add hTwo
  exact ⟨hClause.mono (by omega), (hClause.mul hAtom).mono (by omega)⟩

/-- The derivative coefficient widths fit the padded output word. -/
theorem coefficientOutputWidth_le {I d L k E U s : ℕ} (hd : WithinExponent L d)
    (hL : L ≤ U) (hU : 3 ≤ U) (hs : s * s + 1 ≤ U) (hE : k * (E + 1) ≤ U) :
    (I + s * s + 1) * 2 ^ (k * (E + 1)) + d + d * d + 2 ≤ (I + 1) * 2 ^ (8 * U) := by
  have hInit : I + s * s + 1 ≤ (I + 1) * (s * s + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have hG : WithinExponent U (2 ^ (k * (E + 1))) := Nat.pow_le_pow_right (by decide) hE
  have hD1 := ((WithinExponent.self U).narrow hs).mul hG
  have hD2 : WithinExponent (3 * U) (d + d * d + 2) := by
    have h := (hd.add (hd.mul hd)).add (show WithinExponent 1 2 by decide)
    exact h.mono (by omega)
  have hBoth := (hD1.add hD2).mono (by omega : max (U + U) (3 * U) + 1 ≤ 8 * U)
  have hf : d + d * d + 2 ≤ (I + 1) * (d + d * d + 2) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  calc
    _ = (I + s * s + 1) * 2 ^ (k * (E + 1)) + (d + d * d + 2) := by omega
    _ ≤ ((I + 1) * (s * s + 1)) * 2 ^ (k * (E + 1)) + (I + 1) * (d + d * d + 2) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hInit) hf
    _ = (I + 1) * ((s * s + 1) * 2 ^ (k * (E + 1)) + (d + d * d + 2)) := by
      rw [Nat.mul_assoc (I + 1) (s * s + 1), ← Nat.mul_add]
    _ ≤ _ := Nat.mul_le_mul_left _ hBoth

end PolynomialSystems
