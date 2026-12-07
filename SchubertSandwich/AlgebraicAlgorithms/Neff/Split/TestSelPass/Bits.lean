import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.Defs

/-! # Tests selection, pass block: the bit budget is polynomial -/

namespace RelativizedClasses

/-- The contour endpoint word bound grows at most as the fifth power of the combined parameters. -/
theorem passEndBits_le (d r c S : ℕ) (hS : d + r + c + 2 ≤ S) :
    passEndBits d r c ≤ 25400 * S ^ 5 := by
  have h1 : 1 ≤ S := by omega
  have hd2 : d ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hS2 : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ h1
  have hden : passDen d + 1 ≤ 66 * S ^ 2 := by unfold passDen; omega
  have hsam : passSamples d r c ≤ 192 * S ^ 3 := by
    unfold passSamples
    have e : 192 * S ^ 3 = 64 * S ^ 2 * (3 * S) := by ring
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hd2) (by omega)
  have hprod : (passDen d + 1) * passSamples d r c ≤ 12672 * S ^ 5 := by
    have e : 12672 * S ^ 5 = 66 * S ^ 2 * (192 * S ^ 3) := by ring
    rw [e]
    exact Nat.mul_le_mul hden hsam
  have h5 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := Nat.pow_le_pow_right h1 (by norm_num)
  unfold passEndBits
  omega

/-- A polynomial line-test width gives a polynomial word bound for the entire pass test. -/
theorem passBits_poly {lbits : ℕ → ℕ → ℕ → ℕ}
    (h : ∃ C k : ℕ, ∀ degree pBits endBits,
      lbits degree pBits endBits ≤ C * (degree + pBits + endBits + 2) ^ k) :
    ∃ C k : ℕ, ∀ d r c w, passBits lbits d r c w ≤ C * (d + r + c + w + 2) ^ k := by
  obtain ⟨C0, k0, h0⟩ := h
  refine ⟨C0 * 25401 ^ k0 + 250, 5 * k0 + 3, fun d r c w => ?_⟩
  set S := d + r + c + w + 2 with hSdef
  have h1 : 1 ≤ S := by omega
  have hE := passEndBits_le d r c S (by omega)
  have h5 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := Nat.pow_le_pow_right h1 (by norm_num)
  have hL : lbits d w (passEndBits d r c) ≤ C0 * 25401 ^ k0 * S ^ (5 * k0) := by
    refine (h0 _ _ _).trans ?_
    have hb : d + w + passEndBits d r c + 2 ≤ 25401 * S ^ 5 := by omega
    calc C0 * (d + w + passEndBits d r c + 2) ^ k0 ≤ C0 * (25401 * S ^ 5) ^ k0 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
      _ = C0 * 25401 ^ k0 * S ^ (5 * k0) := by rw [mul_pow, ← pow_mul]; ring
  have hd2 : d ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsam : passSamples d r c ≤ 192 * S ^ 3 := by
    unfold passSamples
    have e : 192 * S ^ 3 = 64 * S ^ 2 * (3 * S) := by ring
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hd2) (by omega)
  have hK : S ^ (5 * k0) ≤ S ^ (5 * k0 + 3) := Nat.pow_le_pow_right h1 (by omega)
  have h3 : S ^ 3 ≤ S ^ (5 * k0 + 3) := Nat.pow_le_pow_right h1 (by omega)
  have hS3 : S ≤ S ^ 3 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 3 := Nat.pow_le_pow_right h1 (by norm_num)
  have hA : C0 * 25401 ^ k0 * S ^ (5 * k0) ≤ C0 * 25401 ^ k0 * S ^ (5 * k0 + 3) :=
    Nat.mul_le_mul_left _ hK
  have e : (C0 * 25401 ^ k0 + 250) * S ^ (5 * k0 + 3) =
      C0 * 25401 ^ k0 * S ^ (5 * k0 + 3) + 250 * S ^ (5 * k0 + 3) := by ring
  rw [e]
  unfold passBits
  omega

end RelativizedClasses
