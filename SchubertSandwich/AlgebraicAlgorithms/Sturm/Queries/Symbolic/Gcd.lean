import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Pivots
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.LeastPivotFlags

/-! # Recovering a monic common factor from polynomial pivot tests -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

namespace SymbolicSturmRow

variable {R K : Type*} [CommRing R] [Field K] [DecidableEq K]

/-- A common-factor search confirms the top-degree fallback and scans lower
determinants only when the second input is nonzero. -/
noncomputable def commonFactorTest {R : Type*} [CommRing R] (a b : SymbolicSturmRow R)
    (m n j : ℕ) (qZero : Bool) : R :=
  if j = m then 1
  else if !qZero && decide (j < m ∧ j ≤ n) then (a.cramerRow b m n j).denominator
  else 0

/-- With nonzero specialized denominators, the symbolic common-factor test is nonzero exactly at a
passing Sylvester flag. -/
theorem commonFactorTest_spec (f : R →+* K) (a b : SymbolicSturmRow R) (j : ℕ)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) :
    let p := a.specialize f
    let q := b.specialize f
    f (a.commonFactorTest b p.natDegree q.natDegree j (decide (q = 0))) ≠ 0 ↔
      leastSylvesterFlag p q j = true := by
  intro p q
  have hflag : (!decide (q = 0) && decide (j < p.natDegree ∧ j ≤ q.natDegree)) = true ↔
      q ≠ 0 ∧ j < p.natDegree ∧ j ≤ q.natDegree := by simp
  unfold commonFactorTest leastSylvesterFlag
  by_cases htop : j = p.natDegree
  · simp [htop]
  by_cases hvalid : q ≠ 0 ∧ j < p.natDegree ∧ j ≤ q.natDegree
  · rw [ite_eq_right htop, ite_eq_left (hflag.mpr hvalid),
      ite_eq_right htop, ite_eq_left hvalid, decide_eq_true_eq]
    exact cramerRow_det_iff f a b j ha hb
  · have hc := fun h => hvalid (hflag.mp h)
    rw [ite_eq_right htop, ite_eq_right hc, ite_eq_right htop, ite_eq_right hvalid]
    simp

/-- The least passing pivot and its Cramer fraction give the normalized common factor. -/
theorem specialize_commonFactor [Infinite K] (f : R →+* K) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : a.specialize f ≠ 0) :
    let p := a.specialize f
    let q := b.specialize f
    let d := EuclideanDomain.gcd p q
    let check := fun j => f (a.commonFactorTest b p.natDegree q.natDegree j (decide (q = 0))) ≠ 0
    let row := a.normalizedAt b p.natDegree q.natDegree d.natDegree
    check d.natDegree ∧ (∀ j < d.natDegree, ¬check j) ∧
      f row.denominator ≠ 0 ∧ row.specialize f = normalize d := by
  intro p q d check row
  obtain ⟨hcheck, hbelow, hrow⟩ := leastSylvesterFlag_spec (q := q) hp
  refine ⟨(commonFactorTest_spec f a b d.natDegree ha hb).mpr hcheck, fun j hj hn => ?_, ?_⟩
  · have h := (commonFactorTest_spec f a b j ha hb).mp hn
    rw [hbelow j hj] at h
    contradiction
  have hflag : f (a.pivotTest b p.natDegree q.natDegree d.natDegree) ≠ 0 := by
    by_cases htop : d.natDegree = p.natDegree
    · simp [pivotTest, htop]
    have hlt : d.natDegree ≤ q.natDegree := by
      by_cases hq : q = 0
      · simp [d, hq, EuclideanDomain.gcd_zero_right] at htop
      · exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right p q) hq
    rw [pivotTest, ite_eq_right htop, ite_eq_left hlt]
    apply (cramerRow_det_iff f a b d.natDegree ha hb).mpr
    unfold leastSylvesterFlag at hcheck
    rw [ite_eq_right htop] at hcheck
    split at hcheck
    · exact decide_eq_true_eq.mp hcheck
    · contradiction
  have h := specialize_normalizedAt f a b d.natDegree ha hb hp hflag
  exact ⟨h.1, h.2.trans hrow⟩

end SymbolicSturmRow

end PolynomialSystems
