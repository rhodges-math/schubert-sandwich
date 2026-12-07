import SchubertSandwich.Paper.ConditionalDecoder.TargetPhysicalPrefix

/-! # Polynomial rank precision for the component width bound -/

namespace Sandwich

/-- The decoder's polynomial choice covers the logarithmic margin and the
uniform component factor of Lemma 6.14. -/
theorem targetRadixPolynomial_gapBudget (k n : ℕ) :
    let b := (targetRadixPolynomialNat k).eval n
    Nat.clog 2 (100 * n) + 4 ≤ b ∧
      3 * (2 * (n * n) + 1) * 2 ^ (n ^ k) ≤ 2 ^ b := by
  dsimp only
  rw [targetRadixPolynomialNat_eval]
  refine ⟨targetRadixPolynomial_clog_le k n, ?_⟩
  have hC : (2 : ℝ) ^ (n ^ k) ≤ (2 : ℝ) ^ ((n + 1) ^ k) :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) k)
  exact_mod_cast targetRadixPolynomial_dominates k n ((2 : ℝ) ^ (n ^ k)) hC

/-- The spacing used in (6.22a) puts the target and its counting cube inside the box. -/
theorem targetRadixPolynomial_spacingBox (k n : ℕ) :
    Nat.clog 2 (100 * n) + 4 ≤ (targetRadixPolynomialNat k).eval n :=
  (targetRadixPolynomial_gapBudget k n).1

/-- The spacing used in (6.22b) absorbs the uniform component width factor. -/
theorem targetRadixPolynomial_spacingWidth (k n : ℕ) :
    3 * (2 * (n * n) + 1) * 2 ^ (n ^ k) ≤ 2 ^ ((targetRadixPolynomialNat k).eval n) :=
  (targetRadixPolynomial_gapBudget k n).2

end Sandwich
