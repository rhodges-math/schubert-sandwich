import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Numerical bounds for the isolating decoder

Two estimates used in Appendix A. The decoder's running time is polynomial in `L`, so it fits
under every printing clock `(L + 1) ^ K` with `K` large. The advice has length polynomial in
`n + log L`, so it fits under `L ^ p` once `L = 2 ^ (D * ⌈log₂ n⌉)` with `D` large and `n`
beyond a cutoff.
-/

namespace StrongHardness

/-- A polynomial running time fits under a large enough polynomial clock. -/
theorem decoderTime_le (C e p q L : ℕ) (hp : 0 < p) (hL1 : 1 ≤ L) :
    (C * (L + 1) ^ e) ^ q ≤ ((L + 1) ^ ((C + e) * q + 1)) ^ p := by
  have hL : 1 ≤ L + 1 := by omega
  have hC : C ≤ (L + 1) ^ C :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) C)
  calc (C * (L + 1) ^ e) ^ q ≤ ((L + 1) ^ C * (L + 1) ^ e) ^ q :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hC) q
    _ = (L + 1) ^ ((C + e) * q) := by rw [← pow_add, ← pow_mul]
    _ ≤ (L + 1) ^ ((C + e) * q + 1) := Nat.pow_le_pow_right hL (by omega)
    _ ≤ ((L + 1) ^ ((C + e) * q + 1)) ^ p := by
        conv_lhs => rw [← pow_one ((L + 1) ^ ((C + e) * q + 1))]
        exact Nat.pow_le_pow_right (Nat.one_le_pow _ _ hL) hp

/-- Advice of length polynomial in `n + ell`, with `ell = D * ⌈log₂ n⌉`, fits under
`(2 ^ ell) ^ p` for a suitable `D` and all large `n`. -/
theorem exists_adviceExponent (A P p q : ℕ) (hp : 0 < p) :
    ∃ D, 0 < D ∧ ∃ cutoff, ∀ n ≥ cutoff,
      (A * (n + D * Nat.clog 2 n + 1) ^ P) ^ q ≤ (2 ^ (D * Nat.clog 2 n)) ^ p := by
  obtain ⟨D, hD⟩ : ∃ D, D = P * q + 1 := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = (A * (D + 2) ^ P) ^ q := ⟨_, rfl⟩
  refine ⟨D, by omega, B + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hclog : Nat.clog 2 n ≤ n :=
    (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le)
  have hlin : n + D * Nat.clog 2 n + 1 ≤ (D + 2) * n := by
    have h1 := Nat.mul_le_mul_left D hclog
    have h2 : (D + 2) * n = D * n + 2 * n := Nat.add_mul D 2 n
    omega
  have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hexp : D = P * q + 1 := hD
  calc (A * (n + D * Nat.clog 2 n + 1) ^ P) ^ q
      ≤ (A * ((D + 2) * n) ^ P) ^ q :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin P)) q
    _ = B * n ^ (P * q) := by
        rw [hBdef, mul_pow (D + 2) n P, ← mul_assoc, mul_pow _ (n ^ P) q, ← pow_mul]
    _ ≤ n * n ^ (P * q) := Nat.mul_le_mul_right _ (by omega)
    _ = n ^ D := by rw [hexp, pow_succ, Nat.mul_comm]
    _ ≤ (2 ^ Nat.clog 2 n) ^ D := Nat.pow_le_pow_left hpow D
    _ = 2 ^ (D * Nat.clog 2 n) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ (2 ^ (D * Nat.clog 2 n)) ^ p := by
        conv_lhs => rw [← pow_one (2 ^ (D * Nat.clog 2 n))]
        exact Nat.pow_le_pow_right (Nat.one_le_two_pow) hp

end StrongHardness
