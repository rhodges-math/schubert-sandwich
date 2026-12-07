import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddress

/-! # A dense coefficient slot is a unique radix-three exponent vector -/

namespace PolynomialSystems

private theorem ternaryDigits_zero {value digits : ℕ} (fit : value < 3 ^ digits)
    (h : ∀ i < digits, value / 3 ^ i % 3 = 0) : value = 0 := by
  induction digits generalizing value with
  | zero => simpa using fit
  | succ digits ih =>
    have hlast := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at hlast
    have hfit : value / 3 < 3 ^ digits := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by
      simpa only [pow_succ] using fit)
    have hzero : value / 3 = 0 := ih hfit (fun i hi => by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 3, ← pow_succ]
      exact h (i + 1) (Nat.succ_lt_succ hi))
    have eq := Nat.mod_add_div value 3
    rw [hlast, hzero, Nat.mul_zero, Nat.zero_add] at eq
    exact eq.symm

/-- In the degree-two literal word, only address zero names the constant monomial. -/
theorem qeDenseMonomial_zero_iff (dimension index : ℕ) (h : index < 3 ^ dimension) :
    (PolynomialSystems.denseMonomial) dimension 3 index = 0 ↔ index = 0 := by
  constructor
  · intro he
    apply ternaryDigits_zero h
    intro i hi
    have hz := congrArg (fun m : Fin dimension →₀ ℕ => m ⟨i, hi⟩) he
    exact hz
  · rintro rfl
    ext i
    change 0 / 3 ^ i.val % 3 = 0
    rw [Nat.zero_div, Nat.zero_mod]

end PolynomialSystems

