import SchubertSandwich.LinearProgramming.Words.Basic

/-! # Binary magnitude budgets for integer arithmetic

These arithmetic bounds certify signed comparison words before their sign is
read. They introduce no programs or alternative integer encoding.
-/

namespace LinearProgramming

/-- Two binary magnitude budgets give an additive budget with one extra bit. -/
theorem abs_add_le_two_pow {a b : ℤ} {u v : ℕ}
    (ha : |a| ≤ (2 : ℤ) ^ u) (hb : |b| ≤ (2 : ℤ) ^ v) :
    |a + b| ≤ (2 : ℤ) ^ (u + v + 1) := by
  calc
    _ ≤ |a| + |b| := abs_add_le _ _
    _ ≤ (2 : ℤ) ^ u + 2 ^ v := add_le_add ha hb
    _ ≤ 2 ^ (u + v) + 2 ^ (u + v) := add_le_add
      (pow_le_pow_right₀ (by norm_num) (by omega))
      (pow_le_pow_right₀ (by norm_num) (by omega))
    _ = _ := by rw [pow_succ]; ring

/-- Subtraction has the same binary magnitude budget as addition. -/
theorem abs_sub_le_two_pow {a b : ℤ} {u v : ℕ}
    (ha : |a| ≤ (2 : ℤ) ^ u) (hb : |b| ≤ (2 : ℤ) ^ v) :
    |a - b| ≤ (2 : ℤ) ^ (u + v + 1) := by
  simpa only [sub_eq_add_neg] using abs_add_le_two_pow ha
    (show |-b| ≤ (2 : ℤ) ^ v by simpa only [abs_neg] using hb)

/-- Multiplication adds the binary magnitude exponents exactly. -/
theorem abs_mul_le_two_pow {a b : ℤ} {u v : ℕ}
    (ha : |a| ≤ (2 : ℤ) ^ u) (hb : |b| ≤ (2 : ℤ) ^ v) :
    |a * b| ≤ (2 : ℤ) ^ (u + v) := by
  rw [abs_mul, pow_add]
  exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

/-- Taking an absolute value preserves its binary magnitude budget. -/
theorem abs_abs_le_two_pow {a : ℤ} {u : ℕ} (ha : |a| ≤ (2 : ℤ) ^ u) :
    abs |a| ≤ (2 : ℤ) ^ u := by simpa only [abs_abs] using ha


/-- The cleared conditioning comparison has a conservative binary magnitude budget. -/
theorem abs_goodComparison_le {S b den q : ℤ} {s t d u : ℕ}
    (hS : |S| ≤ (2 : ℤ) ^ s) (hb : |b| ≤ (2 : ℤ) ^ t)
    (hden : |den| ≤ (2 : ℤ) ^ d) (hq : |q| ≤ (2 : ℤ) ^ u) :
    |4 * S * b - den * q| ≤ (2 : ℤ) ^ (s + t + d + u + 3) := by
  have hleft := abs_mul_le_two_pow (abs_mul_le_two_pow
    (by norm_num : |(4 : ℤ)| ≤ (2 : ℤ) ^ 2) hS) hb
  have hright := abs_mul_le_two_pow hden hq
  have hbound := abs_sub_le_two_pow hleft hright
  simpa only [show 2 + s + t + (d + u) + 1 = s + t + d + u + 3 by omega] using hbound

/-- The cleared inner row-budget comparison has a conservative binary magnitude budget. -/
theorem abs_innerRowComparison_le {S E den R : ℤ} {s e d r : ℕ}
    (hS : |S| ≤ (2 : ℤ) ^ s) (hE : |E| ≤ (2 : ℤ) ^ e)
    (hden : |den| ≤ (2 : ℤ) ^ d) (hR : |R| ≤ (2 : ℤ) ^ r) :
    |2 * S * E - den * R| ≤ (2 : ℤ) ^ (s + e + d + r + 2) := by
  have hleft := abs_mul_le_two_pow (abs_mul_le_two_pow
    (by norm_num : |(2 : ℤ)| ≤ (2 : ℤ) ^ 1) hS) hE
  have hbound := abs_sub_le_two_pow hleft (abs_mul_le_two_pow hden hR)
  simpa only [show 1 + s + e + (d + r) + 1 = s + e + d + r + 2 by omega] using hbound

/-- The cleared inner coordinate comparison has a conservative binary magnitude budget. -/
theorem abs_innerCoordComparison_le {a den R : ℤ} {u d r : ℕ}
    (ha : |a| ≤ (2 : ℤ) ^ u) (hden : |den| ≤ (2 : ℤ) ^ d)
    (hR : |R| ≤ (2 : ℤ) ^ r) :
    abs (|a| - den * R) ≤ (2 : ℤ) ^ (u + d + r + 1) := by
  have hbound := abs_sub_le_two_pow (abs_abs_le_two_pow ha) (abs_mul_le_two_pow hden hR)
  simpa only [show u + (d + r) + 1 = u + d + r + 1 by omega] using hbound

/-- The cleared inner coordinate-row pair comparison has a conservative binary magnitude budget. -/
theorem abs_innerPairComparison_le {a S E den R : ℤ} {u s e d r : ℕ}
    (ha : |a| ≤ (2 : ℤ) ^ u) (hS : |S| ≤ (2 : ℤ) ^ s)
    (hE : |E| ≤ (2 : ℤ) ^ e) (hden : |den| ≤ (2 : ℤ) ^ d)
    (hR : |R| ≤ (2 : ℤ) ^ r) :
    abs (|a| + 2 * S * E - den * R) ≤ (2 : ℤ) ^ (u + s + e + d + r + 3) := by
  have hrow := abs_mul_le_two_pow (abs_mul_le_two_pow
    (by norm_num : |(2 : ℤ)| ≤ (2 : ℤ) ^ 1) hS) hE
  have hleft := abs_add_le_two_pow (abs_abs_le_two_pow ha) hrow
  have hbound := abs_sub_le_two_pow hleft (abs_mul_le_two_pow hden hR)
  simpa only [show u + (1 + s + e) + 1 + (d + r) + 1 = u + s + e + d + r + 3 by omega]
    using hbound

end LinearProgramming
