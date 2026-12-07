import SchubertSandwich.RelativizedClasses.ZimandHardness
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The real-exponent form of the oracle circuit hypothesis -/

namespace RelativizedClasses

open Complexity

private theorem reciprocalExponent_iff {n cost power : ℕ} (hp : 0 < power) :
    (2 : ℝ) ^ ((power : ℝ)⁻¹ * (n : ℝ)) ≤ (cost : ℝ) ↔ 2 ^ n ≤ cost ^ power := by
  have hpos : 0 < (power : ℝ) := by exact_mod_cast hp
  have hbase : 0 ≤ (2 : ℝ) ^ ((power : ℝ)⁻¹ * (n : ℝ)) := by positivity
  have heq : ((power : ℝ)⁻¹ * (n : ℝ)) * (power : ℝ) = (n : ℝ) := by
    rw [mul_comm (power : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  rw [← Real.rpow_le_rpow_iff hbase (Nat.cast_nonneg cost) hpos,
    ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), heq, Real.rpow_natCast, Real.rpow_natCast]
  norm_cast

private theorem exists_reciprocalExponent_le {exponent : ℝ} (he : 0 < exponent) :
    ∃ power : ℕ, 0 < power ∧ (power : ℝ)⁻¹ ≤ exponent := by
  obtain ⟨power, hpow⟩ := exists_nat_ge exponent⁻¹
  have hpos : 0 < (power : ℝ) := (inv_pos.mpr he).trans_le hpow
  refine ⟨power, by exact_mod_cast hpos, ?_⟩
  simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr he) hpow

private theorem reciprocalExponent_le_of_rpow_le {exponent : ℝ} {n cost power : ℕ}
    (h : (power : ℝ)⁻¹ ≤ exponent) (hcost : (2 : ℝ) ^ (exponent * (n : ℝ)) ≤ (cost : ℝ)) :
    (2 : ℝ) ^ ((power : ℝ)⁻¹ * (n : ℝ)) ≤ (cost : ℝ) :=
  (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))).trans hcost

/-- The circuit form with membership gates and a positive real lower-bound exponent. -/
def ZimandCircuitReal : Prop :=
  ∃ (hard spaceComplete : Language), hard ∈ E ∧ PSPACEComplete spaceComplete ∧
    ∃ exponent : ℝ, 0 < exponent ∧ ∃ cutoff : ℕ, ∀ n ≥ cutoff,
      ∀ circuit : OracleCircuit n, circuit.Computes spaceComplete hard →
        (2 : ℝ) ^ (exponent * (n : ℝ)) ≤ (circuit.size : ℝ)

/-- The reciprocal-power and real-exponent oracle circuit models express the same hypothesis. -/
theorem zimandCircuit_iff_real : ZimandCircuit ↔ ZimandCircuitReal := by
  constructor
  · rintro ⟨language, oracle, hE, hQ, power, hp, cutoff, hhard⟩
    refine ⟨language, oracle, hE, hQ, (power : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hp), cutoff, ?_⟩
    intro n hn circuit hc
    exact (reciprocalExponent_iff hp).mpr (hhard n hn circuit hc)
  · rintro ⟨language, oracle, hE, hQ, exponent, he, cutoff, hhard⟩
    obtain ⟨power, hp, hle⟩ := exists_reciprocalExponent_le he
    refine ⟨language, oracle, hE, hQ, power, hp, cutoff, ?_⟩
    intro n hn circuit hc
    exact (reciprocalExponent_iff hp).mp
      (reciprocalExponent_le_of_rpow_le hle (hhard n hn circuit hc))

end RelativizedClasses
