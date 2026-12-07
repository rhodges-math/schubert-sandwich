import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.GcdTree
import Mathlib.Data.Nat.Log
import Mathlib.Data.Multiset.Bind
import Mathlib.Algebra.BigOperators.Intervals

/-! # Recovering multiplicities from parallel squarefree layers -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial Classical BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

/-- Intersect the indexed derivative with the original polynomial. Padding
by the original polynomial keeps every intermediate factor a divisor of it. -/
noncomputable def derivativePrefixLeaf (p : K[X]) (k j : ℕ) : K[X] :=
  if j < k then determinantPolynomialGcdInitial p (derivative^[j] p) else p

private theorem derivativePrefixLeaf_dvd (p : K[X]) (k j : ℕ) : derivativePrefixLeaf p k j ∣ p := by
  unfold derivativePrefixLeaf
  split_ifs
  · rw [determinantPolynomialGcdInitial_eq, normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_left _ _
  · exact dvd_rfl

/-- All prefixes use the same depth, based on the degree of the polynomial. -/
noncomputable def derivativePrefixFactor (p : K[X]) (k : ℕ) : K[X] :=
  polynomialGcdTree (derivativePrefixLeaf p k) (p.natDegree.log2 + 1) 0

/-- Each layer keeps one copy of the roots surviving the derivative prefix. -/
noncomputable def derivativePrefixLayer (p : K[X]) (k : ℕ) : K[X] :=
  determinantSquarefreePart (derivativePrefixFactor p k)

/-- The prefix factor divides the original polynomial. -/
theorem derivativePrefixFactor_dvd (p : K[X]) (k : ℕ) : derivativePrefixFactor p k ∣ p :=
  polynomialGcdTree_dvd _ (fun j => derivativePrefixLeaf_dvd p k j) _ _

private theorem derivativePrefixFactor_isRoot_map {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (f : K →+* L) {p : K[X]} (hp : p ≠ 0) {k : ℕ} (hk : 0 < k) (hk' : k ≤ p.natDegree) (z : L) :
    ((derivativePrefixFactor p k).map f).IsRoot z ↔ k ≤ (p.map f).rootMultiplicity z := by
  have hnonzero : p.map f ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr hp
  have hcap : k ≤ 2 ^ (p.natDegree.log2 + 1) := hk'.trans (Nat.lt_log2_self.le)
  rw [derivativePrefixFactor, ← dvd_iff_isRoot, dvd_map_polynomialGcdTree]
  simp only [zero_mul, zero_add]
  have hder : k ≤ (p.map f).rootMultiplicity z ↔
      ∀ j < k, (derivative^[j] (p.map f)).IsRoot z := by
    rw [show k = k - 1 + 1 by omega, ← Nat.lt_iff_add_one_le,
      lt_rootMultiplicity_iff_isRoot_iterate_derivative hnonzero]
    apply forall_congr'
    intro j
    rw [← Nat.lt_succ_iff]
  rw [hder]
  constructor
  · intro h j hj
    have hh := h j (hj.trans_le hcap)
    rw [derivativePrefixLeaf, ite_eq_left hj, dvd_map_determinantPolynomialGcdInitial,
      ← Polynomial.iterate_derivative_map] at hh
    exact dvd_iff_isRoot.mp hh.2
  · intro h j hj
    have hp' : X - C z ∣ p.map f := (dvd_iff_isRoot).mpr (h 0 hk)
    rw [derivativePrefixLeaf]
    by_cases hj' : j < k
    · rw [ite_eq_left hj', dvd_map_determinantPolynomialGcdInitial,
      ← Polynomial.iterate_derivative_map]
      exact ⟨hp', dvd_iff_isRoot.mpr (h j hj')⟩
    · rwa [ite_eq_right hj']

/-- The k-th squarefree layer contains exactly one copy of any root whose
multiplicity is at least k. -/
theorem derivativeLayer_rootMultiplicity_map {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (f : K →+* L) [CharZero K] {p : K[X]} (hp : p ≠ 0) {k : ℕ}
    (hk : 0 < k) (hk' : k ≤ p.natDegree) (z : L) :
    ((derivativePrefixLayer p k).map f).rootMultiplicity z =
      if k ≤ (p.map f).rootMultiplicity z then 1 else 0 := by
  have hf : derivativePrefixFactor p k ≠ 0 := fun h =>
    hp (zero_dvd_iff.mp (h ▸ derivativePrefixFactor_dvd p k))
  rw [derivativePrefixLayer, determinantSquarefreePart_eq hf,
    neffSquarefreePart_rootMultiplicity_map f hf]
  simp only [derivativePrefixFactor_isRoot_map f hp hk hk' z]

end PolynomialSystems
