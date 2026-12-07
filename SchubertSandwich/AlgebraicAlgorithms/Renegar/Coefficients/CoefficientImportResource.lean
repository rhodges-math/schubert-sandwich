import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.CoefficientImportSize

/-! # Resource bounds for the coefficient import phase -/

namespace PolynomialSystems

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems

private theorem add_le_two_pow_succ {x y e : ℕ}
    (hx : x ≤ 2 ^ e) (hy : y ≤ 2 ^ e) : x + y ≤ 2 ^ (e + 1) := by
  rw [pow_succ]
  omega

private theorem multiply_le_two_pow_add {x y e f : ℕ}
    (hx : x ≤ 2 ^ e) (hy : y ≤ 2 ^ f) : x * y ≤ 2 ^ (e + f) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem two_pow_mono_le {x e f : ℕ} (hx : x ≤ 2 ^ e) (hef : e ≤ f) : x ≤ 2 ^ f :=
  hx.trans (Nat.pow_le_pow_right (by decide) hef)

end RelativizedClasses
