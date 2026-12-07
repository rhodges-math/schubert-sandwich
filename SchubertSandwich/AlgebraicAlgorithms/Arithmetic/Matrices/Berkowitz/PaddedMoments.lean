import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Parallel

/-! # Berkowitz moments computed with one fixed matrix order -/

namespace PolynomialSystems.Berkowitz

open Matrix

variable {R : Type*} [CommRing R] {n N : ℕ}

private theorem zeroPadded_pow_succ (M : Matrix (Fin n) (Fin n) R) (hn : n ≤ N) (k : ℕ) :
    (zeroPadded N M) ^ (k + 1) = zeroPadded N (M ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, zeroPadded_mul _ _ hn, ← pow_succ]

/-- Use the same matrix width for the row, the principal tail, and the column.
The padded product at the leading entry recovers the original moment. -/
theorem moment_eq_padded_product (r c : Fin n → R) (M : Matrix (Fin n) (Fin n) R) (k : ℕ)
    (hn : n ≤ N) (hN : 0 < N) :
    let L : Matrix (Fin 1) (Fin n) R := Matrix.of fun _ j => r j
    let C : Matrix (Fin n) (Fin 1) R := Matrix.of fun i _ => c i
    ((zeroPadded N L * (zeroPadded N M) ^ k) * zeroPadded N C) ⟨0, hN⟩ ⟨0, hN⟩ = moment r c
      M k := by
  let L : Matrix (Fin 1) (Fin n) R := Matrix.of fun _ j => r j
  let C : Matrix (Fin n) (Fin 1) R := Matrix.of fun i _ => c i
  have hMoment (j : ℕ) : ((L * M ^ j) * C) (0 : Fin 1) 0 = moment r c M j := by
    simp only [moment, Matrix.mul_apply, Matrix.of_apply, L, C]
  change ((zeroPadded N L * (zeroPadded N M) ^ k) * zeroPadded N C) ⟨0, hN⟩ ⟨0, hN⟩ = _
  cases k with
  | zero =>
    rw [pow_zero, Matrix.mul_one, zeroPadded_mul _ _ hn, ← hMoment, pow_zero, Matrix.mul_one]
    rfl
  | succ j =>
    rw [zeroPadded_pow_succ M hn, zeroPadded_mul _ _ hn, zeroPadded_mul _ _ hn, ← hMoment]
    rfl

end PolynomialSystems.Berkowitz
