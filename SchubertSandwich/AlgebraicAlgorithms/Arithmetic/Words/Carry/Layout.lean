import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.LayerSchedule

/-! # Fixed-width register layout for carry circuits -/

namespace RelativizedClasses

/-- Each register bank has room for two words or a square array of carry blocks. -/
def carryBankSize (n : ℕ) : ℕ := 2 * n * n

/-- Address a carry register by bank, row and column. -/
def carryWire (n bank row col : ℕ) : ℕ := bank * carryBankSize n + row * n + col

/-- Seven banks suffice for the two input words, the carry reduction and the final sum. -/
def carryWidth (n : ℕ) : ℕ := 7 * carryBankSize n

/-- The two input words fit at the start of the first bank. -/
theorem carry_inputs_le_width {n : ℕ} (hn : 0 < n) : 2 * n ≤ carryWidth n := by
  have h := Nat.mul_le_mul_left (2 * n) (show 1 ≤ n by omega)
  have h' := Nat.mul_le_mul_right (carryBankSize n) (show 1 ≤ 7 by decide)
  simp only [mul_one] at h
  simp only [one_mul] at h'
  exact h.trans h'

private theorem carryRowOffset_lt_bank {n row col : ℕ} (hr : row < n + n) (hc : col < n) :
    row * n + col < carryBankSize n := by
  calc
    row * n + col < (row + 1) * n := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ carryBankSize n := by
      simpa only [carryBankSize, Nat.two_mul] using Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr)

/-- Addresses within one bank are below the total register width. -/
theorem carryWire_lt_width {n bank row col : ℕ} (hb : bank < 7) (hr : row < n + n) (hc : col < n) :
    carryWire n bank row col < carryWidth n := by
  have ho := carryRowOffset_lt_bank hr hc
  unfold carryWire carryWidth
  calc
    bank * carryBankSize n + row * n + col < (bank + 1) * carryBankSize n := by
      rw [Nat.add_mul, one_mul]
      omega
    _ ≤ 7 * carryBankSize n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)

private theorem carryBank_pos {n : ℕ} (hn : 0 < n) : 0 < carryBankSize n := by
  exact Nat.mul_pos (Nat.mul_pos (by decide) hn) hn

/-- The quotient by the bank size recovers the bank of a valid wire address. -/
theorem carryWire_bank {n bank row col : ℕ} (hr : row < n + n) (hc : col < n) :
    carryWire n bank row col / carryBankSize n = bank := by
  have ho := carryRowOffset_lt_bank hr hc
  rw [carryWire, Nat.add_assoc, Nat.mul_comm bank, Nat.mul_add_div (carryBank_pos (by omega)),
    Nat.div_eq_of_lt ho, add_zero]

/-- The bank remainder recovers the linear position within a valid bank. -/
theorem carryWire_offset {n bank row col : ℕ} (hr : row < n + n) (hc : col < n) :
    carryWire n bank row col % carryBankSize n = row * n + col := by
  rw [carryWire, Nat.add_assoc, Nat.mul_comm bank, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (carryRowOffset_lt_bank hr hc)]

/-- Division by the word width gives the row within a bank. -/
theorem carryWire_row {n bank row col : ℕ} (hr : row < n + n) (hc : col < n) :
    carryWire n bank row col % carryBankSize n / n = row := by
  rw [carryWire_offset hr hc, Nat.mul_comm row, Nat.mul_add_div (by omega : 0 < n),
    Nat.div_eq_of_lt hc, add_zero]

/-- Reduction modulo the word width gives the column within a bank. -/
theorem carryWire_col {n bank row col : ℕ} (hr : row < n + n) (hc : col < n) :
    carryWire n bank row col % carryBankSize n % n = col := by
  rw [carryWire_offset hr hc, Nat.mul_comm row, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

end RelativizedClasses
