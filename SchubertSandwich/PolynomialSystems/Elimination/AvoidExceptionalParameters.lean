import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Bounds.Basic

/-! # A decreasing sequence of positive parameters avoiding finitely many exceptions -/

namespace PolynomialSystems

open Set Filter Topology

/-- A tail of the reciprocal integers avoids any specified finite subset of the
complex plane while staying in the interval `(0,1]`. -/
theorem exists_decreasing_avoid_parameters (bad : Set ℂ) (hb : bad.Finite) :
    ∃ t : ℕ → ℝ, StrictAnti t ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ k, 0 < t k ∧ t k ≤ 1 ∧ (t k : ℂ) ∉ bad := by
  let s := fun k : ℕ => (1 : ℝ) / (k + 1)
  have hs (k : ℕ) : 0 < s k := div_pos zero_lt_one (by positivity)
  have hsAnti : StrictAnti s := by
    intro i j hij
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast Nat.add_lt_add_right hij 1
  let badIndex := (fun k : ℕ => (s k : ℂ)) ⁻¹' bad
  have hinj : Function.Injective (fun k : ℕ => (s k : ℂ)) := Complex.ofReal_injective.comp
    hsAnti.injective
  have hBadIndex : badIndex.Finite := hb.preimage hinj.injOn
  obtain ⟨b, hbnd⟩ := hBadIndex.bddAbove
  let t := fun k => s (k + (b + 1))
  have htAnti : StrictAnti t := fun _ _ h => hsAnti (Nat.add_lt_add_right h _)
  have hlim : Tendsto t atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat (b + 1))
  refine ⟨t, htAnti, hlim, fun k => ⟨hs _, ?_, ?_⟩⟩
  · exact (hsAnti.antitone (Nat.zero_le _)).trans (by simp [s])
  · intro hk
    have h := hbnd (show k + (b + 1) ∈ badIndex from hk)
    omega

end PolynomialSystems
