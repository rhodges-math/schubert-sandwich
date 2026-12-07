import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds
import Mathlib.Data.Nat.Log

/-! # Exponent budgets for the sparse Sturm query list -/

namespace PolynomialSystems

open WithinExponent

/-- Two sparse retained monomials may be multiplied before the next rank compression. -/
def sparseSturmSupport (rootCap : ℕ) : ℕ :=
  2 * max 1 (Nat.log 2 rootCap)

/-- A slot is unused or specifies an input test raised to the first or second power. -/
def sparseSturmQueryCount (testCount rootCap : ℕ) : ℕ :=
  (2 * testCount + 1) ^ sparseSturmSupport rootCap

/-- A factor bound within exponent `L` needs at most `2 * max 1 L` nonzero exponents per sparse
query. -/
theorem sparseSturmSupport_le {D L : ℕ} (hD : WithinExponent L D) :
    sparseSturmSupport D ≤ 2 * max 1 L := by
  apply Nat.mul_le_mul_left
  apply max_le_max le_rfl
  exact (Nat.log_mono_right hD).trans_eq (Nat.log_pow (by decide : 1 < 2) L)

/-- The register exponent grows polynomially in the logarithms of the two input sizes. -/
theorem sparseSturmQueryCount_le {m D M L : ℕ} (hm : WithinExponent M m) (hD : WithinExponent L D) :
    WithinExponent ((M + 2) * (2 * max 1 L)) (sparseSturmQueryCount m D) := by
  have h2 : WithinExponent 1 2 := le_rfl
  have hBase : WithinExponent (M + 2) (2 * m + 1) := by
    simpa only [Nat.add_comm 1 M, Nat.add_assoc] using (h2.mul hm).succ
  exact (hBase.pow _).mono (Nat.mul_le_mul_left _ (sparseSturmSupport_le hD))

end PolynomialSystems
