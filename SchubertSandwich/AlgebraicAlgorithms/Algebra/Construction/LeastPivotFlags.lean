import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.LeastSylvesterPivot

/-! # The candidate flags and the common factor returned by their first success -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- The initial degree is a fallback; all smaller candidates use the coefficient determinant. -/
noncomputable def leastSylvesterFlag (p q : K[X]) (degree : ℕ) : Bool :=
  if degree = p.natDegree then true
  else if q ≠ 0 ∧ degree < p.natDegree ∧ degree ≤ q.natDegree then
    decide ((remainderSylvesterMatrix p q degree).det ≠ 0)
  else false

/-- The selected numerator is the normalized input at the fallback degree and the Cramer row
elsewhere. -/
noncomputable def leastSylvesterRow (p q : K[X]) (degree : ℕ) : K[X] :=
  if degree = p.natDegree then normalize p else remainderMonicPolynomial p q degree

/-- The first passing row returns the normalized gcd even for equal input degrees. -/
theorem leastSylvesterFlag_spec {p q : K[X]} (hp : p ≠ 0) :
    let d := EuclideanDomain.gcd p q
    leastSylvesterFlag p q d.natDegree = true ∧
      (∀ j < d.natDegree, leastSylvesterFlag p q j = false) ∧
      leastSylvesterRow p q d.natDegree = normalize d := by
  intro d
  let g := normalize d
  have hdivP : d ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hdivQ : d ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hd : d ≠ 0 := fun e => hp (zero_dvd_iff.mp (e ▸ hdivP))
  have hp' : d.natDegree ≤ p.natDegree := natDegree_le_of_dvd hdivP hp
  have hbelow (j : ℕ) (hj : j < d.natDegree) : leastSylvesterFlag p q j = false := by
    by_cases hq : q = 0
    · simp [leastSylvesterFlag, hq, ne_of_lt (hj.trans_le hp')]
    · have hq' : d.natDegree ≤ q.natDegree := natDegree_le_of_dvd hdivQ hq
      have hP := hj.trans_le hp'
      have hQ := hj.le.trans hq'
      rw [leastSylvesterFlag, ite_eq_right hP.ne, ite_eq_left ⟨hq, hP, hQ⟩,
        remainderSylvesterMatrix_zero_below_gcd hj hP hQ]
      simp
  by_cases hdeg : d.natDegree = p.natDegree
  · refine ⟨by simp only [leastSylvesterFlag, hdeg, ite_true], hbelow, ?_⟩
    rw [leastSylvesterRow, ite_eq_left hdeg]
    have hnorm : g ∣ normalize p :=
      dvd_normalize_iff.mpr ((normalize_associated d).dvd.trans hdivP)
    have hlead : g.leadingCoeff = (normalize p).leadingCoeff :=
      (monic_normalize hd).trans (monic_normalize hp).symm
    exact (eq_of_dvd_of_natDegree_le_of_leadingCoeff hnorm (by
      simp only [natDegree_normalize, g, hdeg, le_refl]) hlead).symm
  · have hP : d.natDegree < p.natDegree := lt_of_le_of_ne hp' hdeg
    have hq : q ≠ 0 := by
      intro e
      have he : d = p := by dsimp only [d]; rw [e, EuclideanDomain.gcd_zero_right]
      rw [he] at hP
      exact hP.false
    have hQ : d.natDegree ≤ q.natDegree := natDegree_le_of_dvd hdivQ hq
    obtain ⟨hdet, hrow⟩ := remainderSylvesterMatrix_at_gcd hp hq hP
    refine ⟨?_, hbelow, ?_⟩
    · rw [leastSylvesterFlag, ite_eq_right hdeg, ite_eq_left ⟨hq, hP, hQ⟩, decide_eq_true hdet]
    · rw [leastSylvesterRow, ite_eq_right hdeg]
      exact hrow

end PolynomialSystems
