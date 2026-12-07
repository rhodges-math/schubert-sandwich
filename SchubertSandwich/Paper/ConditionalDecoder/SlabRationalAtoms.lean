import SchubertSandwich.PolynomialSystems.DecoderEncoding.RationalPolynomial
import SchubertSandwich.Paper.ConditionalTargetLiftSlab

/-! # The unscaled signed slab atoms have rational coefficients -/

noncomputable section

namespace Sandwich

open PolynomialSystems MvPolynomial RealAlgebraicSets

/-- A real scalar given by a rational coefficient. -/
def rationalScalar (r : ℝ) : Prop := ∃ q : ℚ, r = q

private theorem rationalScalar_C {σ : Type*} {r : ℝ} (hr : rationalScalar r) :
    RationalPolynomial (C (σ := σ) r) := by
  obtain ⟨q, rfl⟩ := hr
  exact rationalPolynomial_C q

private theorem rationalScalar_pow {r : ℝ} (hr : rationalScalar r) (n : ℕ) :
    rationalScalar (r ^ n) := by
  obtain ⟨q, rfl⟩ := hr
  exact ⟨q ^ n, by push_cast; rfl⟩

private theorem rationalScalar_mul {r s : ℝ} (hr : rationalScalar r) (hs : rationalScalar s) :
    rationalScalar (r * s) := by
  obtain ⟨q, rfl⟩ := hr
  obtain ⟨p, rfl⟩ := hs
  exact ⟨q * p, by push_cast; rfl⟩

private theorem rationalPolynomial_one {σ : Type*} :
    RationalPolynomial (1 : MvPolynomial σ ℝ) := ⟨1, map_one _⟩

private theorem rationalPolynomial_zero {σ : Type*} :
    RationalPolynomial (0 : MvPolynomial σ ℝ) := ⟨0, map_zero _⟩

private theorem rationalScalar_radix (b : ℕ) : rationalScalar (targetRadix b) := by
  use ((2 : ℚ) ^ b)⁻¹
  simp [targetRadix]

private theorem rationalScalar_prefix {L : ℕ} (b i s : ℕ) (a : Fin L → Bool) :
    rationalScalar (targetPrefix b i s a) := by
  let ρ := ((2 : ℚ) ^ b)⁻¹
  refine ⟨∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val + 1 < s),
    if a r then ρ ^ (i * (r.val + 1)) else 0, ?_⟩
  rw [targetPrefix, Rat.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases a r <;> simp [targetDigit, ρ, targetRadix]

end Sandwich
