import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdRepresentative
import SchubertSandwich.AlgebraicAlgorithms.Algebra.GcdTreeRegisterBound
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.GcdTree
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.SturmLeadingSigns

/-! # Integer common-factor trees and normalized polynomial divisibility -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- Every polynomial is a nonzero scalar times its normalization, including the zero input. -/
theorem exists_ne_zero_scale_normalize {K : Type*} [Field K] [DecidableEq K] (p : K[X]) :
    ∃ a : K, a ≠ 0 ∧ p = C a * normalize p := by
  by_cases h : p = 0
  · exact ⟨1, one_ne_zero, by simp [h]⟩
  · exact ⟨p.leadingCoeff, leadingCoeff_ne_zero.mpr h, polynomial_eq_leadingCoeff_mul_normalize h⟩

/-- The normalized gcd depends only on both input normalizations. -/
theorem normalize_gcd_congr {K : Type*} [Field K] [DecidableEq K] {p q r s : K[X]}
    (hp : normalize p = normalize r) (hq : normalize q = normalize s) :
    normalize (EuclideanDomain.gcd p q) = normalize (EuclideanDomain.gcd r s) := by
  obtain ⟨a, ha, hpa⟩ := exists_ne_zero_scale_normalize p
  obtain ⟨b, hb, hqb⟩ := exists_ne_zero_scale_normalize q
  obtain ⟨c, hc, hrc⟩ := exists_ne_zero_scale_normalize r
  obtain ⟨d, hd, hsd⟩ := exists_ne_zero_scale_normalize s
  calc
    normalize (EuclideanDomain.gcd p q) =
        normalize (EuclideanDomain.gcd (C a * normalize p) (C b * normalize q)) :=
      congrArg normalize (congrArg₂ EuclideanDomain.gcd hpa hqb)
    _ = normalize (EuclideanDomain.gcd (normalize p) (normalize q)) :=
      normalizedGcd_mul_constants _ _ ha hb
    _ = normalize (EuclideanDomain.gcd (normalize r) (normalize s)) := by rw [hp, hq]
    _ = normalize (EuclideanDomain.gcd (C c * normalize r) (C d * normalize s)) :=
      (normalizedGcd_mul_constants _ _ hc hd).symm
    _ = normalize (EuclideanDomain.gcd r s) :=
      (congrArg normalize (congrArg₂ EuclideanDomain.gcd hrc hsd)).symm

end PolynomialSystems

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

private abbrev ratMap := Int.castRingHom ℚ

/-- The exact unreduced GCD uses the first nonzero frame, with the zero first operand handled
directly. -/
noncomputable def integerGcdPair (p r : ℤ[X]) (size : ℕ) : ℤ[X] :=
  if p = 0 then r else integerGcdCandidate p r
    (EuclideanDomain.gcd (p.map ratMap) (r.map ratMap)).natDegree size

/-- The integer representative has the correct normalization for all pairs. -/
theorem integerGcdPair_normalize (p r : ℤ[X]) {size : ℕ}
    (hs : p.natDegree + r.natDegree ≤ size) :
    normalize ((integerGcdPair p r size).map ratMap) =
      normalize (EuclideanDomain.gcd (p.map ratMap) (r.map ratMap)) := by
  by_cases hp : p = 0
  · subst p
    simp [integerGcdPair]
  · rw [integerGcdPair, ite_eq_right hp]
    exact (integerGcdCandidate_spec hp hs).2

/-- The degree of the output never exceeds the larger of the two operand degrees. -/
theorem integerGcdPair_degree_le (p r : ℤ[X]) {size : ℕ}
    (hs : p.natDegree + r.natDegree ≤ size) :
    (integerGcdPair p r size).natDegree ≤ max p.natDegree r.natDegree := by
  by_cases hp : p = 0
  · simp [integerGcdPair, hp]
  · have hm : (p.map ratMap) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp
    have he := congrArg natDegree (integerGcdPair_normalize p r hs)
    have hinj : Function.Injective ratMap := Int.cast_injective
    simp only [natDegree_normalize, natDegree_map_eq_of_injective hinj] at he
    rw [he]
    exact (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left (p.map ratMap) (r.map ratMap))
      hm).trans
      ((natDegree_map_eq_of_injective hinj p).le.trans (le_max_left _ _))

/-- A balanced reduction tree retains the integer representative at each node. -/
noncomputable def integerGcdTree (size : ℕ) (values : ℕ → ℤ[X]) : ℕ → ℕ → ℤ[X]
  | 0, block => values block
  | level + 1, block => integerGcdPair (integerGcdTree size values level (2 * block))
      (integerGcdTree size values level (2 * block + 1)) size

/-- One common matrix dimension fits every level, and normalization recovers the checked GCD
tree. -/
theorem integerGcdTree_spec (degree size : ℕ) (values : ℕ → ℤ[X])
    (h : ∀ j, (values j).natDegree ≤ degree) (hs : degree + degree ≤ size)
    (level block : ℕ) :
    let P := integerGcdTree size values level block
    P.natDegree ≤ degree ∧
      normalize (P.map ratMap) =
        normalize (polynomialGcdTree (fun j => (values j).map ratMap) level block) := by
  induction level generalizing block with
  | zero =>
    exact ⟨h block, rfl⟩
  | succ level ih =>
    let p := integerGcdTree size values level (2 * block)
    let r := integerGcdTree size values level (2 * block + 1)
    obtain ⟨hp, hnp⟩ := ih (2 * block)
    obtain ⟨hr, hnr⟩ := ih (2 * block + 1)
    have hsum : p.natDegree + r.natDegree ≤ size := (Nat.add_le_add hp hr).trans hs
    constructor
    · exact (integerGcdPair_degree_le p r hsum).trans (max_le hp hr)
    · change normalize ((integerGcdPair p r size).map ratMap) = _
      rw [integerGcdPair_normalize p r hsum, polynomialGcdTree, determinantPolynomialGcdInitial_eq,
        normalize_idem]
      exact normalize_gcd_congr hnp hnr

end RelativizedClasses
