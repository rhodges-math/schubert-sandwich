import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.AugmentedColumns
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.Queries

/-! # A degree-address cap independent of the signed arithmetic word width -/

namespace PolynomialSystems

open Polynomial

private theorem normalizedGCD_quotient_dvd (p g : Polynomial ℝ) (hp : p ≠ 0) :
    p / normalize (EuclideanDomain.gcd p g) ∣ p := by
  let a := EuclideanDomain.gcd p g
  have hdiv : a ∣ p := EuclideanDomain.gcd_dvd_left p g
  have ha : a ≠ 0 := fun hz => hp (zero_dvd_iff.mp (hz ▸ hdiv))
  have hd : normalize a ∣ p := (normalize_associated a).dvd.trans hdiv
  refine ⟨normalize a, ?_⟩
  rw [mul_comm, EuclideanDomain.mul_div_cancel' (monic_normalize ha).ne_zero hd]

private theorem determinantSquarefreePart_degree_le {p : Polynomial ℝ} (hp : p ≠ 0) :
    (determinantSquarefreePart p).natDegree ≤ p.natDegree := by
  rw [determinantSquarefreePart_eq hp, neffSquarefreePart]
  exact natDegree_le_of_dvd (normalizedGCD_quotient_dvd _ _ hp) hp

private theorem determinantNonzeroTestPart_degree_le {p g : Polynomial ℝ} (hp : p ≠ 0) :
    (determinantNonzeroTestPart p g).natDegree ≤ p.natDegree := by
  let a := EuclideanDomain.gcd p g
  have hdiv : a ∣ p := EuclideanDomain.gcd_dvd_left p g
  have ha : a ≠ 0 := fun hz => hp (zero_dvd_iff.mp (hz ▸ hdiv))
  have hd : normalize a ∣ p := (normalize_associated a).dvd.trans hdiv
  rw [determinantNonzeroTestPart, determinantPolynomialGcdInitial_eq,
    determinantPolynomialQuotient_eq hp (monic_normalize ha).ne_zero (natDegree_le_of_dvd hd hp)]
  exact natDegree_le_of_dvd (normalizedGCD_quotient_dvd _ _ hp) hp

/-- Bounds the input and intermediate degrees read by all the branch tags. -/
def samplingTarskiDegreeBound (n d : ℕ) : ℕ :=
  sampleFactorBound n d + sparseSturmSupport (sampleFactorBound n d) * (2 * sampleTestDegreeBound
    n d)

/-- The address exponent is obtained from a polynomial degree bound. -/
def samplingTarskiAddressExponent (n d : ℕ) : ℕ := (samplingTarskiDegreeBound n d).log2 + 2

/-- The sampling Tarski degree bound fits strictly inside its allocated address space. -/
theorem samplingTarskiDegreeBound_lt (n d : ℕ) :
    samplingTarskiDegreeBound n d < 2 ^ samplingTarskiAddressExponent n d := by
  let D := samplingTarskiDegreeBound n d
  have h : D < 2 ^ (D.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) D
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

/-- The preprocessing scans involve divisors and the derivative times the test. -/
theorem SymbolicSturmRow.tarskiTags_fits {p g : Polynomial ℝ} (hp : p ≠ 0)
    {P G cap : ℕ} (hpDegree : p.natDegree ≤ P) (hgDegree : g.natDegree ≤ G)
    (hcap : P + G < cap) : (tarskiTags p g).Fits cap := by
  let h := determinantSquarefreePart p
  let a := determinantNonzeroTestPart h g
  have hh : h ≠ 0 := by
    change determinantSquarefreePart p ≠ 0
    rw [determinantSquarefreePart_eq hp, neffSquarefreePart]
    intro hz
    exact hp (zero_dvd_iff.mp (hz ▸ normalizedGCD_quotient_dvd p p.derivative hp))
  have hp' := ((natDegree_derivative_le p).trans (Nat.sub_le _ _)).trans hpDegree
  have hrep := (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left p p.derivative) hp).trans hpDegree
  have hs := (determinantSquarefreePart_degree_le hp).trans hpDegree
  have hc := (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left h g) hh).trans hs
  have ha := (determinantNonzeroTestPart_degree_le (g := g) hh).trans hs
  have had := ((natDegree_derivative_le a).trans (Nat.sub_le _ _)).trans ha
  have hmul := (natDegree_mul_le (p := a.derivative) (q := g)).trans (Nat.add_le_add had hgDegree)
  change p.natDegree < cap ∧ p.derivative.natDegree < cap ∧
    (EuclideanDomain.gcd p p.derivative).natDegree < cap ∧ h.natDegree < cap ∧
    g.natDegree < cap ∧ (EuclideanDomain.gcd h g).natDegree < cap ∧ a.natDegree < cap ∧
    (a.derivative * g).natDegree < cap
  have hP := (Nat.le_add_right P G).trans_lt hcap
  have hG := (Nat.le_add_left G P).trans_lt hcap
  exact ⟨hpDegree.trans_lt hP, hp'.trans_lt hP, hrep.trans_lt hP, hs.trans_lt hP,
    hgDegree.trans_lt hG,
    hc.trans_lt hP, ha.trans_lt hP, hmul.trans_lt hcap⟩

end PolynomialSystems
