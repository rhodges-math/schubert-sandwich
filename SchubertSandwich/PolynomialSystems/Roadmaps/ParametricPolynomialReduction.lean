import SchubertSandwich.PolynomialSystems.Elimination.CoefficientDegrees
import SchubertSandwich.PolynomialSystems.Roadmaps.ParametricPowerReduction

/-! # Normal forms of parametric polynomials -/

namespace PolynomialSystems

open Finset MvPolynomial

variable {K σ : Type*} [Field K] [Fintype σ]

/-- Reducing every monomial in a polynomial gives a representative in the
same quotient with bounded exponents and bounded coefficient degrees. -/
theorem exists_parameterNormalForm_of_polynomial
    (I : Ideal (MvPolynomial σ (Polynomial K)))
    {D : σ → ℕ} {L B : ℕ} (tails : σ → MvPolynomial σ (Polynomial K))
    (hdegree : ∀ i, (tails i).totalDegree < D i)
    (hcoeff : ∀ i e, ((tails i).coeff e).natDegree ≤ L)
    (hrelations : ∀ i, X i ^ D i + tails i ∈ I)
    (p : MvPolynomial σ (Polynomial K)) (hp : HasCoefficientDegreeBound p B) :
    ∃ r : MvPolynomial σ (Polynomial K),
      (∀ e ∈ r.support, ∀ i, e i < D i) ∧
      HasCoefficientDegreeBound r (B + L * p.totalDegree) ∧ p - r ∈ I := by
  classical
  let s := p.support
  choose normal hsmall hcoeff' hmem using
    fun e : s => exists_parameterNormalForm I tails hdegree hcoeff hrelations e.val
  let r := ∑ e : s, C (p.coeff e.val) * normal e
  refine ⟨r, ?_, ?_, ?_⟩
  · intro e he i
    by_contra! hi
    have hz (f : s) : (normal f).coeff e = 0 :=
      notMem_support_iff.mp fun h => (Nat.not_lt_of_ge hi) (hsmall f e h i)
    exact mem_support_iff.mp he (by simp [r, coeff_C_mul, hz])
  · apply HasCoefficientDegreeBound.sum
    intro e _
    have hc := HasCoefficientDegreeBound.C (σ := σ) (p.coeff e.val) (hp e.val)
    exact (hc.mul (show HasCoefficientDegreeBound (normal e) (L * e.val.degree) from hcoeff'
      e)).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_left L (le_totalDegree e.property)) B)
  · have hdecomp : p = ∑ e : s, C (p.coeff e.val) * monomial e.val 1 := by
      conv_lhs => rw [p.as_sum, ← Finset.sum_coe_sort s]
      apply Finset.sum_congr rfl
      intro e _
      rw [C_mul_monomial, mul_one]
    rw [hdecomp, show r = ∑ e : s, C (p.coeff e.val) * normal e from rfl,
      ← Finset.sum_sub_distrib]
    apply I.sum_mem
    intro e _
    rw [← mul_sub]
    exact I.mul_mem_left _ (hmem e)

end PolynomialSystems
