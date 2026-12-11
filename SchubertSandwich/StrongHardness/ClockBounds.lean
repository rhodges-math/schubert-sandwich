import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Nat.Size

/-! # Polynomial overhead in binary printing clocks

A natural polynomial is bounded by a power times a constant. Powers
of the binary input length can be paid for by a linear amount in the
corresponding unary length.
-/

namespace StrongHardness

/-- A natural polynomial is bounded by its value at one times the degree power. -/
theorem natPolynomial_eval_le (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range n, Polynomial.eval_eq_sum_range 1]
  simp only [one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hid : i ≤ p.natDegree := by
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  exact Nat.mul_le_mul_left _ <| (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) hid)

/-- Each fixed power is bounded by a fixed multiple of a base-two exponential. -/
theorem exists_power_le_mul_exp (degree : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, (n + 1) ^ degree ≤ C * 2 ^ n := by
  have hd := tendsto_pow_const_div_const_pow_of_one_lt degree (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hd).2 1 zero_lt_one)
  let small := (Finset.range N).sup fun n => (n + 1) ^ degree
  have hlarge (n : ℕ) (hn : n + 1 ≥ N) : (n + 1) ^ degree ≤ 2 * 2 ^ n := by
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1))).mp (hN (n + 1) hn)
    rw [one_mul, pow_succ, mul_comm] at h
    exact_mod_cast h.le
  refine ⟨max small 2, fun n => ?_⟩
  by_cases hn : n + 1 ≥ N
  · exact (hlarge n hn).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  · have hn' : n < N := by omega
    have hsmall : (n + 1) ^ degree ≤ small :=
      Finset.le_sup (f := fun n => (n + 1) ^ degree) (Finset.mem_range.mpr hn')
    exact (hsmall.trans (le_max_left _ _)).trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))

/-- The exponential of a binary numeral's length is at most twice the successor of its value. -/
theorem binaryLength_exp_le (n : ℕ) : 2 ^ n.bits.length ≤ 2 * (n + 1) := by
  rw [Nat.size_eq_bits_len]
  cases h : Nat.size n with
  | zero => omega
  | succ l =>
    have hp : 2 ^ l ≤ n := Nat.lt_size.mp (by rw [h]; omega)
    rw [pow_succ, Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left _ (hp.trans (Nat.le_succ _))

/-- Evaluating a polynomial on the binary length costs at most a fixed multiple
of the original unary length plus one. -/
theorem exists_polynomial_bits_le_linear (p : Polynomial ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, p.eval n.bits.length ≤ C * (n + 1) := by
  obtain ⟨C, hC⟩ := exists_power_le_mul_exp p.natDegree
  refine ⟨2 * (p.eval 1 * C), fun n => ?_⟩
  have hsize := binaryLength_exp_le n
  calc
    _ ≤ p.eval 1 * (n.bits.length + 1) ^ p.natDegree := natPolynomial_eval_le p _
    _ ≤ p.eval 1 * (C * 2 ^ n.bits.length) := Nat.mul_le_mul_left _ (hC _)
    _ ≤ p.eval 1 * (C * (2 * (n + 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsize)
    _ = _ := by ac_rfl

/-- A natural polynomial is monotone on natural arguments. -/
theorem natPolynomial_eval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range a, Polynomial.eval_eq_sum_range b]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)

end StrongHardness
