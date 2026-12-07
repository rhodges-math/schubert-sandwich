
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.CoordinateDegree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic

/-! # Coefficient heights for the two coordinate resultants -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

private theorem abs_coeff_mul_le {p q : ℤ[X]} {K k : ℕ} (hk : k ≤ K)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hp : ∀ i ≤ K, |(p.coeff i : ℝ)| ≤ B) (hq : ∀ i ≤ K, |(q.coeff i : ℝ)| ≤ C) :
    |((p * q).coeff k : ℝ)| ≤ (K + 1 : ℝ) * (B * C) := by
  rw [coeff_mul, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.antidiagonal k, B * C := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_antidiagonal.mp hi
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul (hp _ (by omega)) (hq _ (by omega)) (abs_nonneg _) hB
    _ ≤ _ := by
      simp only [Finset.sum_const, Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_succ]
      have hc : (k : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast (Nat.succ_le_succ hk)
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg hB hC)

private theorem abs_coeff_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (K : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ∀ j ≤ K, |((f i).coeff j : ℝ)| ≤ B)
    (k : ℕ) (hk : k ≤ K) :
    |((∏ i ∈ s, f i).coeff k : ℝ)| ≤ ((K + 1 : ℝ) * B) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split <;> norm_num
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.card_insert_of_notMem his, pow_succ']
    have he := abs_coeff_mul_le hk hB
      (pow_nonneg (mul_nonneg (by positivity) hB) s.card)
      (hf i (Finset.mem_insert_self i s)) (fun j hj =>
        ih (fun l hl => hf l (Finset.mem_insert_of_mem hl)) j hj)
    simpa only [mul_assoc] using he

private theorem rootCoordinateSylvester_coeff_abs_le (p : ℤ[X]) (n : ℕ)
    (coord : RootCoordinate) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ j ≤ n, |(p.coeff j : ℝ)| ≤ B)
    (i j : Fin (n + n)) (k : ℕ) :
    |(((rootCoordinateEquation p n coord false).sylvester
        (rootCoordinateEquation p n coord true) n n i j).coeff k : ℝ)| ≤
      (n + 1 : ℝ) ^ 2 * (B * 2 ^ n) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact rootCoordinateEquation_coeff_abs_le p n coord true hB hp _ _
    · simp only [coeff_zero, Int.cast_zero, abs_zero]
      positivity
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact rootCoordinateEquation_coeff_abs_le p n coord false hB hp _ _
    · simp only [coeff_zero, Int.cast_zero, abs_zero]
      positivity

private theorem coeff_abs_le_of_unit_smul (u : ℤˣ) (p : ℤ[X]) (k : ℕ) :
    |((u • p).coeff k : ℝ)| = |(p.coeff k : ℝ)| := by
  obtain h | h := Int.units_eq_one_or u
  · simp [h]
  · simp [h, Units.smul_def]

/-- The determinant coefficient is bounded by the number of permutations times
the coefficient bound for one product. -/
theorem rootCoordinateResultant_coeff_abs_le (p : ℤ[X]) (n : ℕ) (coord : RootCoordinate)
    {height : ℝ} (hB : 0 ≤ height) (hp : ∀ j ≤ n, |(p.coeff j : ℝ)| ≤ height)
    (k : ℕ) :
    |((rootCoordinateResultant p n coord).coeff k : ℝ)| ≤
      (((n + n).factorial : ℕ) : ℝ) *
        (((n * n + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) ^ 2 * (height * 2 ^ n))) ^ (n + n) := by
  let B := (n + 1 : ℝ) ^ 2 * (height * 2 ^ n)
  have hBp : 0 ≤ B := by dsimp [B]; positivity
  by_cases hk : k ≤ n * n
  · let M := (rootCoordinateEquation p n coord false).sylvester
      (rootCoordinateEquation p n coord true) n n
    change |(M.det.coeff k : ℝ)| ≤ _
    rw [Matrix.det_apply, finsetSum_coeff, Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin (n + n)), (((n * n + 1 : ℕ) : ℝ) * B) ^ (n + n) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [coeff_abs_le_of_unit_smul]
        simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_succ] using
          abs_coeff_prod_le univ (fun i => M (σ i) i) (n * n) hBp
            (fun i _ l _ => rootCoordinateSylvester_coeff_abs_le p n coord hB hp _ _ _) k hk
      _ = _ := by simp [Fintype.card_perm, B]
  · rw [coeff_eq_zero_of_natDegree_lt
      ((rootCoordinateResultant_natDegree_le p n coord).trans_lt (lt_of_not_ge hk))]
    simp only [Int.cast_zero, abs_zero]
    positivity

/-- In particular both the degree and binary coefficient height of the
retained-coordinate polynomial are polynomial in the original bounds. -/
theorem rootCoordinateResultant_coeff_bits (p : ℤ[X]) (n m : ℕ) (coord : RootCoordinate)
    (hp : ∀ j ≤ n, |(p.coeff j : ℝ)| ≤ 2 ^ m) (k : ℕ) :
    |((rootCoordinateResultant p n coord).coeff k : ℝ)| ≤
      2 ^ ((n + n) ^ 2 + (n * n + m + 3 * n) * (n + n)) := by
  have hn : (n + 1 : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))
  have hk : ((n * n + 1 : ℕ) : ℝ) ≤ 2 ^ (n * n) := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n * n)))
  have hfac : ((n + n).factorial : ℝ) ≤ 2 ^ ((n + n) ^ 2) := by
    exact_mod_cast calc
      (n + n).factorial ≤ (n + n) ^ (n + n) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (n + n)) ^ (n + n) :=
        Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
      _ = _ := by rw [← pow_mul, pow_two (n + n)]
  have hsingle : ((n * n + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) ^ 2 * ((2 : ℝ) ^ m * 2 ^ n)) ≤
      (2 : ℝ) ^ (n * n + m + 3 * n) := by
    calc
      _ ≤ (2 : ℝ) ^ (n * n) * (((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ m * 2 ^ n)) := by
        apply mul_le_mul hk _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 2) (by positivity)
      _ = _ := by
        simp only [← pow_mul, ← pow_add]
        congr 1
        omega
  refine (rootCoordinateResultant_coeff_abs_le p n coord (by positivity) hp k).trans ?_
  rw [show (2 : ℝ) ^ ((n + n) ^ 2 + (n * n + m + 3 * n) * (n + n)) =
    2 ^ ((n + n) ^ 2) * (2 ^ (n * n + m + 3 * n)) ^ (n + n) from by rw [pow_add, pow_mul]]
  exact mul_le_mul hfac (pow_le_pow_left₀ (by positivity) hsingle _) (by positivity) (by positivity)

end PolynomialSystems
