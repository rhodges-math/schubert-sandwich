import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.TranscriberOracleSize
import SchubertSandwich.RelativizedClasses.ZimandSeparation

/-! # Exponential oracle-circuit hardness separates PSPACE from EXP

Every language in PSPACE reduces in polynomial time to the fixed PSPACE-complete language, so it
has polynomial-size oracle circuits with membership gates for that language. If PSPACE = EXP,
the hard language of the circuit hypothesis lies in PSPACE, contradicting its exponential bound.
-/

namespace RelativizedClasses

open Asymptotics Complexity Filter

/-- Every fixed power of the input length is eventually below the corresponding power of two. -/
theorem eventually_pow_lt_two_pow (degree : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ degree < 2 ^ n := by
  have ho := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) degree
    (by norm_num : 1 < (2 : ℝ))
  filter_upwards [ho.bound (by norm_num : 0 < (1 / 2 : ℝ))] with n hn
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  have hn' : (n : ℝ) ^ degree ≤ (1 / 2) * (2 : ℝ) ^ n := by
    simpa only [norm_pow, Real.norm_natCast, Real.norm_ofNat] using hn
  have hlt : (n : ℝ) ^ degree < (2 : ℝ) ^ n := hn'.trans_lt (by linarith)
  exact_mod_cast hlt

/-- Almost-everywhere exponential oracle-circuit hardness separates PSPACE from EXP. -/
theorem pspace_ne_exp_of_zimandCircuit (h : ZimandCircuit) : PSPACE ≠ EXP := by
  obtain ⟨hard, spaceComplete, hE, hcomplete, power, _, cutoff, hhard⟩ := h
  intro heq
  have hspace : hard ∈ PSPACE := heq ▸ E_subset_EXP hE
  obtain ⟨exponent, hcircuit⟩ := exists_pspace_queryOracleCircuit hspace hcomplete 1
  obtain ⟨bound, hbound⟩ := eventually_atTop.mp (eventually_pow_lt_two_pow (exponent * power))
  obtain ⟨n, hcut, hbig, htwo⟩ : ∃ n : ℕ, cutoff ≤ n ∧ bound ≤ n ∧ 2 ≤ n :=
    ⟨max (max cutoff bound) 2, by omega, by omega, by omega⟩
  obtain ⟨circuit, hsize, hval⟩ := hcircuit [] n n htwo (by simp)
  have hcomputes : circuit.Computes spaceComplete hard := fun x => by
    simpa only [List.nil_append] using hval x
  have hlower := hhard n hcut circuit hcomputes
  have hupper : circuit.size ^ power ≤ n ^ (exponent * power) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hsize power
  exact absurd (hlower.trans hupper) (not_le.mpr (hbound n hbig))

/-- The hypothesis agrees with its real-exponent form and separates PSPACE from EXP. -/
theorem zimandHypotheses_spec :
    (ZimandCircuit ↔ ZimandCircuitReal) ∧ (ZimandCircuitReal → PSPACE ≠ EXP) :=
  ⟨zimandCircuit_iff_real, fun h => pspace_ne_exp_of_zimandCircuit (zimandCircuit_iff_real.mpr h)⟩

end RelativizedClasses
