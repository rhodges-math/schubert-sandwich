import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.RealRoots

/-! # Explicit initial precision for the real-root split recursion -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- The common guard and error exponents use only polynomial arithmetic on
the degree, radius, separation and requested accuracy. -/
def neffInputRecursionBudget (degree radius separation precision : ℕ) : NeffRecursionBudget :=
  ⟨degree, radius + 2, separation + 10, precision + separation + degree + 7⟩

/-- The fixed radius and separation margins hold for the initialized budget. -/
theorem neffInputRecursionBudget_guard (degree radius separation precision : ℕ) :
    (neffInputRecursionBudget degree radius separation precision).Guard
      ((2 : ℝ) ^ radius) ((1 / 2 : ℝ) ^ separation) := by
  let b := neffInputRecursionBudget degree radius separation precision
  let R := (2 : ℝ) ^ radius
  let σ := (1 / 2 : ℝ) ^ separation
  let ε := b.error
  let δ := (1 / 2 : ℝ) ^ b.clearanceBits
  have hσ₀ : 0 < σ := by dsimp [σ]; positivity
  have hσ₁ : σ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hδ : δ = σ / 1024 := by
    change (1 / 2 : ℝ) ^ (separation + 10) = _
    rw [pow_add]
    dsimp only [σ]
    ring
  have hε : ((degree : ℝ) + 1) * ε ≤ σ / 128 := by
    have hn : (degree : ℝ) + 1 ≤ (2 : ℝ) ^ degree := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := degree))
    have he : 0 ≤ ε := by dsimp [ε, NeffRecursionBudget.error]; positivity
    have ht := mul_le_mul_of_nonneg_right hn he
    refine ht.trans ?_
    have hp : (1 / 2 : ℝ) ^ precision ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hδ₀ : (2 : ℝ) ^ degree * (1 / 2 : ℝ) ^ degree = 1 := by rw [← mul_pow]; norm_num
    change (2 : ℝ) ^ degree * (1 / 2 : ℝ) ^ (precision + separation + degree + 7) ≤ σ / 128
    rw [pow_add, pow_add _ (precision + separation), pow_add _ precision]
    calc
      _ = (1 / 2 : ℝ) ^ precision * (σ / 128) := by
        dsimp only [σ]
        linear_combination ((1 / 2 : ℝ) ^ precision * (1 / 2 : ℝ) ^ separation / 128) * hδ₀
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hp
  change b.Guard R σ
  refine ⟨by positivity, ?_, ?_⟩
  · change R + (degree : ℝ) * ε + 16 * δ ≤ (2 : ℝ) ^ (radius + 2)
    have he : 0 ≤ ε := by dsimp [ε, NeffRecursionBudget.error]; positivity
    rw [hδ, pow_add]
    change R + (degree : ℝ) * ε + 16 * (σ / 1024) ≤ R * (2 : ℝ) ^ 2
    linarith
  · change 2 * ((degree : ℝ) + 1) * ε + 160 * δ < σ
    rw [hδ]
    linarith

/-- The sum of the node errors fits the requested absolute tolerance. -/
theorem neffInputRecursionBudget_error (degree radius separation precision : ℕ) :
    (↑(24 * (degree.log2 + 1) : ℕ) : ℝ) *
      (neffInputRecursionBudget degree radius separation precision).error ≤ (1 / 2 : ℝ) ^
        precision := by
  have hn : degree.log2 + 1 ≤ 2 ^ degree := by
    by_cases h : degree = 0
    · simp [h]
    · have hh : degree.log2 ≤ degree := Nat.log2_le_self _
      exact (Nat.succ_le_succ hh).trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := degree)))
  have hd : (↑(24 * (degree.log2 + 1) : ℕ) : ℝ) ≤ 32 * (2 : ℝ) ^ degree := by
    exact_mod_cast (show 24 * (degree.log2 + 1) ≤ 32 * 2 ^ degree from
      (Nat.mul_le_mul_left _ hn).trans (Nat.mul_le_mul_right _ (by decide)))
  let e := (1 / 2 : ℝ) ^ (precision + separation + degree + 7)
  change (↑(24 * (degree.log2 + 1) : ℕ) : ℝ) * e ≤ _
  refine (mul_le_mul_of_nonneg_right hd (by dsimp [e]; positivity)).trans ?_
  have hsep : (1 / 2 : ℝ) ^ separation ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : (2 : ℝ) ^ degree * (1 / 2 : ℝ) ^ degree = 1 := by rw [← mul_pow]; norm_num
  change 32 * (2 : ℝ) ^ degree * (1 / 2 : ℝ) ^ (precision + separation + degree + 7) ≤ _
  rw [pow_add, pow_add _ (precision + separation), pow_add _ precision]
  calc
    _ = (1 / 2 : ℝ) ^ precision * ((1 / 2 : ℝ) ^ separation / 4) := by
      linear_combination ((1 / 2 : ℝ) ^ precision * (1 / 2 : ℝ) ^ separation / 4) * hpow
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith)

end PolynomialSystems
