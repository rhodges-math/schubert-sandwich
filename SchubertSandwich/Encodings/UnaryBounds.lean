import Complexitylib.Classes.P
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Polynomial size bounds for unary outputs

A polynomial-time unary producer has polynomially bounded values. The output
length theorem and a coefficient sum give a single constant times a power bound.
-/

namespace Encodings

open Complexity

/-- A natural polynomial is bounded by its coefficient sum times a shifted degree power. -/
theorem polynomial_eval_le_shifted_power (p : Polynomial ℕ) (x : ℕ) :
    p.eval x ≤ p.eval 1 * (x + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range x]
  calc
    (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i) ≤
        ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (x + 1) ^ p.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      exact (Nat.pow_le_pow_left (Nat.le_succ x) i).trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ x + 1)
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    _ = p.eval 1 * (x + 1) ^ p.natDegree := by
      rw [← Finset.sum_mul]
      congr 1
      simp only [Polynomial.eval_eq_sum_range, one_pow, mul_one]

/-- Polynomial-time unary values satisfy one global constant-times-power input-size bound. -/
theorem unaryFn_power_bound {f : List Bool → ℕ} (hf : UnaryFn f) :
    ∃ C k : ℕ, ∀ z : List Bool, f z ≤ C * (z.length + 1) ^ k := by
  obtain ⟨p, hp⟩ := Cobham.output_length_poly_of_mem_FP hf
  refine ⟨p.eval 1, p.natDegree, fun z => ?_⟩
  have hvalue : f z ≤ p.eval z.length := by
    simpa only [List.length_replicate] using hp z
  exact hvalue.trans (polynomial_eval_le_shifted_power p z.length)

/-- Two unary polynomial-time output lengths admit one polynomial bound on their sum. -/
theorem unaryFn_sum_power_bound {f g : List Bool → ℕ} (hf : UnaryFn f) (hg : UnaryFn g) :
    ∃ C k : ℕ, ∀ z : List Bool, f z + g z ≤ C * (z.length + 1) ^ k :=
  unaryFn_power_bound (hf.add hg)

end Encodings
