import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Polynomials below half exponentials -/

namespace RelativizedClasses

open Filter
open scoped Topology

/-- A fixed polynomial is eventually smaller than an exponential with half the input length. -/
theorem polynomial_lt_half_exponential (constant degree : ℕ) :
    ∃ cutoff : ℕ, ∀ n ≥ cutoff, constant * (n + 1) ^ degree < 2 ^ (n / 2) := by
  let scale := constant * 2 ^ degree + 1
  have scale_pos : 0 < scale := by simp [scale]
  have eps_pos : 0 < (1 : ℝ) / (2 * (scale : ℝ)) := by positivity
  have limit := tendsto_pow_const_div_const_pow_of_one_lt degree (by norm_num : (1 : ℝ) < 2)
  obtain ⟨threshold, below⟩ := eventually_atTop.1 (limit.eventually (gt_mem_nhds eps_pos))
  refine ⟨2 * threshold, fun n hn => ?_⟩
  let m := n / 2
  have above : threshold ≤ m + 1 := by dsimp [m]; omega
  have small : ((m + 1 : ℕ) : ℝ) ^ degree / (2 : ℝ) ^ (m + 1) <
      1 / (2 * (scale : ℝ)) := below (m + 1) above
  have real_bound : ((m + 1 : ℕ) : ℝ) ^ degree * (2 * (scale : ℝ)) <
      (2 : ℝ) ^ (m + 1) := by
    have cross := (div_lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (m + 1))
      (by positivity : 0 < 2 * (scale : ℝ))).mp small
    simpa only [one_mul] using cross
  have bound : (m + 1) ^ degree * (2 * scale) < 2 ^ (m + 1) := by exact_mod_cast real_bound
  have scale_bound : constant * 2 ^ degree ≤ scale := by simp [scale]
  have address_bound : n + 1 ≤ 2 * (m + 1) := by dsimp [m]; omega
  have final_bound : scale * (m + 1) ^ degree < 2 ^ m := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2)
    simpa only [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using bound
  calc
    constant * (n + 1) ^ degree ≤ constant * (2 * (m + 1)) ^ degree :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left address_bound _)
    _ = (constant * 2 ^ degree) * (m + 1) ^ degree := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ scale * (m + 1) ^ degree := Nat.mul_le_mul_right _ scale_bound
    _ < 2 ^ (n / 2) := final_bound

/-- A small padded-address circuit still uses less than the hardness threshold after fixed
polynomial overhead in its size and the input length. -/
theorem exists_circuitPower_for_workspace {linearBound overhead degree workspacePower : ℕ}
    (linear_pos : 0 < linearBound) (degree_pos : 0 < degree)
    (workspace_pos : 0 < workspacePower) :
    ∃ power cutoff : ℕ, 0 < power ∧
      ∀ n ≥ cutoff, ∀ m ≤ linearBound * n, ∀ size ≥ 1,
        size ^ power < 2 ^ m → (overhead * (n + size + 1) ^ degree) ^ workspacePower < 2 ^ n := by
  let d := degree * workspacePower
  let factor := overhead ^ workspacePower * 2 ^ d
  obtain ⟨cutoff, hcutoff⟩ := polynomial_lt_half_exponential (2 * factor) d
  refine ⟨d * (2 * linearBound), cutoff, Nat.mul_pos (Nat.mul_pos degree_pos workspace_pos)
    (Nat.mul_pos (by decide) linear_pos), ?_⟩
  intro n hn m hm size hsize hsmall
  have addr : m ≤ (n / 2 + 1) * (2 * linearBound) := by
    calc
      m ≤ linearBound * n := hm
      _ ≤ linearBound * ((n / 2 + 1) * 2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl
  have low : size ^ d < 2 ^ (n / 2 + 1) := by
    apply lt_of_not_ge
    intro large
    have power_large := Nat.pow_le_pow_left large (2 * linearBound)
    rw [← pow_mul, ← pow_mul] at power_large
    have two := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) addr
    exact (not_lt_of_ge (two.trans power_large)) hsmall
  have arg_bound : n + size + 1 ≤ (n + 1) * (2 * size) := by
    calc
      n + size + 1 ≤ (n + 1) * (size + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  calc
    (overhead * (n + size + 1) ^ degree) ^ workspacePower ≤
        (overhead * ((n + 1) * (2 * size)) ^ degree) ^ workspacePower :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left arg_bound _)) _
    _ = factor * (n + 1) ^ d * size ^ d := by
      simp only [mul_pow, ← pow_mul, factor, d]
      ring
    _ ≤ factor * (n + 1) ^ d * 2 ^ (n / 2 + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt low)
    _ = (2 * factor * (n + 1) ^ d) * 2 ^ (n / 2) := by rw [pow_succ]; ac_rfl
    _ < 2 ^ (n / 2) * 2 ^ (n / 2) :=
      Nat.mul_lt_mul_of_pos_right (hcutoff n hn) (by positivity)
    _ ≤ 2 ^ n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

end RelativizedClasses
