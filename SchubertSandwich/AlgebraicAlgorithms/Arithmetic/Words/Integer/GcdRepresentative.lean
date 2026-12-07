import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.RemainderCramer
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.LeastPivotFlags

/-! # Unreduced integer representatives in a balanced polynomial common-factor tree -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- A nonzero scalar leaves the divisors of a polynomial unchanged. -/
theorem dvd_C_mul_iff_of_ne_zero {K : Type*} [Field K] {u : K} (hu : u ≠ 0) (p r : K[X]) :
    r ∣ C u * p ↔ r ∣ p := by
  constructor
  · intro h
    have he : C u⁻¹ * (C u * p) = p := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
    exact he ▸ dvd_mul_of_dvd_right h _
  · exact fun h => dvd_mul_of_dvd_right h _

/-- Independent nonzero scalar factors on the operands do not change their monic gcd. -/
theorem normalizedGcd_mul_constants {K : Type*} [Field K] [DecidableEq K] (p r : K[X])
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    normalize (EuclideanDomain.gcd (C u * p) (C v * r)) = normalize (EuclideanDomain.gcd p r) := by
  apply normalize_eq_normalize_iff.mpr
  constructor
  · apply EuclideanDomain.dvd_gcd
    · exact (dvd_C_mul_iff_of_ne_zero hu _ _).mp (EuclideanDomain.gcd_dvd_left _ _)
    · exact (dvd_C_mul_iff_of_ne_zero hv _ _).mp (EuclideanDomain.gcd_dvd_right _ _)
  · apply EuclideanDomain.dvd_gcd
    · exact (dvd_C_mul_iff_of_ne_zero hu _ _).mpr (EuclideanDomain.gcd_dvd_left _ _)
    · exact (dvd_C_mul_iff_of_ne_zero hv _ _).mpr (EuclideanDomain.gcd_dvd_right _ _)

/-- The monic row is recovered by normalizing any nonzero constant multiple of it. -/
theorem normalize_C_mul_of_monic {K : Type*} [Field K] [DecidableEq K] {u : K}
    (hu : u ≠ 0) {p : K[X]} (hp : p.Monic) : normalize (C u * p) = p := by
  calc
    normalize (C u * p) = normalize p :=
      normalize_eq_normalize_iff.mpr ⟨(dvd_C_mul_iff_of_ne_zero hu p (C u * p)).mp dvd_rfl,
        (dvd_C_mul_iff_of_ne_zero hu p p).mpr dvd_rfl⟩
    _ = p := hp.normalize_eq_self

end PolynomialSystems

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

private abbrev ratMap := Int.castRingHom ℚ

/-- The least valid coefficient frame returns either the input or an integer Cramer numerator. -/
noncomputable def integerGcdCandidate (p r : ℤ[X]) (degree size : ℕ) : ℤ[X] :=
  if degree = p.natDegree then p else integerRemainderNumerator p r degree size

/-- At the first flagged degree the output is a nonzero integer representative of the common
factor. -/
theorem integerGcdCandidate_spec {p r : ℤ[X]} (hp : p ≠ 0) {size : ℕ}
    (hs : p.natDegree + r.natDegree ≤ size) :
    let P := p.map ratMap
    let Q := r.map ratMap
    let j := (EuclideanDomain.gcd P Q).natDegree
    let output := integerGcdCandidate p r j size
    output ≠ 0 ∧ normalize (output.map ratMap) = normalize (EuclideanDomain.gcd P Q) := by
  intro P Q j output
  have hcast : Function.Injective ratMap := Int.cast_injective
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff hcast).mpr hp
  have hPdeg : P.natDegree = p.natDegree := natDegree_map_eq_of_injective hcast p
  have hQdeg : Q.natDegree = r.natDegree := natDegree_map_eq_of_injective hcast r
  obtain ⟨hflag, _, hrow⟩ := leastSylvesterFlag_spec (q := Q) hP
  change leastSylvesterFlag P Q j = true at hflag
  change leastSylvesterRow P Q j = _ at hrow
  have hjcount : remainderCoefficientCount P Q j ≤ size := by
    unfold remainderCoefficientCount
    rw [hPdeg, hQdeg]
    omega
  by_cases heq : j = p.natDegree
  · have h : j = P.natDegree := heq.trans hPdeg.symm
    rw [leastSylvesterRow, ite_eq_left h] at hrow
    change integerGcdCandidate p r j size ≠ 0 ∧
      normalize ((integerGcdCandidate p r j size).map ratMap) = _
    rw [integerGcdCandidate, ite_eq_left heq]
    exact ⟨hp, hrow⟩
  · have h : j ≠ P.natDegree := fun he => heq (he.trans hPdeg)
    have hpq : Q ≠ 0 ∧ j < P.natDegree ∧ j ≤ Q.natDegree := by
      rw [leastSylvesterFlag, ite_eq_right h] at hflag
      by_contra hpq
      simp only [ite_eq_right hpq, Bool.false_eq_true] at hflag
    have hdet : (remainderSylvesterMatrix P Q j).det ≠ 0 := by
      rw [leastSylvesterFlag, ite_eq_right h, ite_eq_left hpq, decide_eq_true_eq] at hflag
      exact hflag
    rw [leastSylvesterRow, ite_eq_right h] at hrow
    let d := (remainderCramerWordMatrix p r j (remainderCoefficientCount P Q j)
      (remainderCoefficientCount P Q j) size).det
    have hd : (d : ℚ) ≠ 0 := by
      have he := remainderCramerWordMatrix_denominator p r j size hjcount
      change (d : ℚ) = _ at he
      exact he.symm ▸ hdet
    have hmap : output.map ratMap = C (d : ℚ) * remainderMonicPolynomial P Q j := by
      change (integerGcdCandidate p r j size).map ratMap = _
      rw [integerGcdCandidate, ite_eq_right heq]
      exact integerRemainderNumerator_map p r j size hjcount hdet
    have hm := (remainderMonicPolynomial_isMonicOfDegree hpq.2.1 hpq.2.2 hdet).monic
    refine ⟨?_, ?_⟩
    · intro hzero
      rw [hzero, Polynomial.map_zero] at hmap
      exact (mul_ne_zero (C_ne_zero.mpr hd) hm.ne_zero) hmap.symm
    · rw [hmap, normalize_C_mul_of_monic hd hm, hrow]

/-- The first nonzero integer row has exactly the selected degree. -/
theorem integerGcdCandidate_natDegree {p r : ℤ[X]} (hp : p ≠ 0) {size : ℕ}
    (hs : p.natDegree + r.natDegree ≤ size) :
    let P := p.map ratMap
    let Q := r.map ratMap
    let j := (EuclideanDomain.gcd P Q).natDegree
    (integerGcdCandidate p r j size).natDegree = j := by
  intro P Q j
  have hf : Function.Injective ratMap := Int.cast_injective
  have h := congrArg Polynomial.natDegree (integerGcdCandidate_spec hp hs).2
  rw [natDegree_normalize, natDegree_map_eq_of_injective hf, natDegree_normalize] at h
  exact h

end RelativizedClasses
