import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdTree
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.IntegralLayers

/-! # The integer gcd bank recovers the normalized derivative-prefix factor -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- A nonzero scalar does not affect normalization. -/
theorem normalize_C_mul_ne_zero {K : Type*} [Field K] [DecidableEq K] {u : K}
    (hu : u ≠ 0) (p : K[X]) : normalize (C u * p) = normalize p :=
  normalize_eq_normalize_iff.mpr ⟨(dvd_C_mul_iff_of_ne_zero hu p (C u * p)).mp dvd_rfl,
    (dvd_C_mul_iff_of_ne_zero hu p p).mpr dvd_rfl⟩

/-- Normalizing every leaf is sufficient for the complete balanced GCD. -/
theorem polynomialGcdTree_normalize_congr {K : Type*} [Field K] [DecidableEq K] {f g : ℕ → K[X]}
    (h : ∀ j, normalize (f j) = normalize (g j)) (level block : ℕ) :
    normalize (polynomialGcdTree f level block) = normalize (polynomialGcdTree g level block) := by
  induction level generalizing block with
  | zero => exact h block
  | succ level ih =>
    simp only [polynomialGcdTree, determinantPolynomialGcdInitial_eq, normalize_idem]
    exact normalize_gcd_congr (ih (2 * block)) (ih (2 * block + 1))

end PolynomialSystems

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

private abbrev ratMap := Int.castRingHom ℚ

/-- Start each indexed derivative with an integer common factor of the source polynomial. -/
noncomputable def integerDerivativePrefixLeaf (p : ℤ[X]) (k size j : ℕ) : ℤ[X] :=
  if j < k then integerGcdPair p (derivative^[j] p) size else p

/-- The unreduced prefix uses the complete balanced bank with the same depth as the factor. -/
noncomputable def integerDerivativePrefixFactor (p : ℤ[X]) (k size : ℕ) : ℤ[X] :=
  integerGcdTree size (integerDerivativePrefixLeaf p k size) (p.natDegree.log2 + 1) 0

private theorem iterateDerivative_natDegree_le {R : Type*} [Semiring R] (p : R[X]) (r : ℕ) :
    (derivative^[r] p).natDegree ≤ p.natDegree :=
  (natDegree_iterate_derivative p r).trans (Nat.sub_le _ _)

private theorem integerDerivativePrefixLeaf_degree {p : ℤ[X]} {size : ℕ}
    (h : p.natDegree + p.natDegree ≤ size) (k j : ℕ) :
    (integerDerivativePrefixLeaf p k size j).natDegree ≤ p.natDegree := by
  unfold integerDerivativePrefixLeaf
  split
  · have hj := iterateDerivative_natDegree_le p j
    exact (integerGcdPair_degree_le p (derivative^[j] p) ((Nat.add_le_add_left hj _).trans h)).trans
      (max_le le_rfl hj)
  · exact le_rfl

/-- The integer coefficient bank reconstructs the prescribed prefix factor up to a nonzero
scalar. -/
theorem integerDerivativePrefixFactor_normalize {p : ℤ[X]} {size : ℕ}
    (h : p.natDegree + p.natDegree ≤ size) (k : ℕ) :
    normalize ((integerDerivativePrefixFactor p k size).map ratMap) =
      normalize (derivativePrefixFactor (p.map ratMap) k) := by
  have hinj : Function.Injective ratMap := Int.cast_injective
  have hdegree : (p.map ratMap).natDegree = p.natDegree := natDegree_map_eq_of_injective hinj _
  let depth := p.natDegree.log2 + 1
  let val := integerDerivativePrefixLeaf p k size
  let p' := p.map ratMap
  have hV (j : ℕ) : normalize ((val j).map ratMap) = normalize (derivativePrefixLeaf p' k j) := by
    unfold val p' integerDerivativePrefixLeaf derivativePrefixLeaf
    by_cases hj : j < k
    · rw [ite_eq_left hj, ite_eq_left hj, integerGcdPair_normalize p (derivative^[j] p)
        ((Nat.add_le_add_left (iterateDerivative_natDegree_le p j) _).trans h),
        Polynomial.iterate_derivative_map, determinantPolynomialGcdInitial_eq, normalize_idem]
    · rw [ite_eq_right hj, ite_eq_right hj]
  unfold integerDerivativePrefixFactor derivativePrefixFactor
  rw [hdegree]
  exact ((integerGcdTree_spec p.natDegree size val (integerDerivativePrefixLeaf_degree h k) h
    depth 0).2).trans
    (polynomialGcdTree_normalize_congr hV depth 0)


/-- Padding by the original polynomial retains its degree bound throughout the prefix tree. -/
theorem integerDerivativePrefixFactor_degree_le {p : ℤ[X]} {size : ℕ}
    (h : p.natDegree + p.natDegree ≤ size) (k : ℕ) :
    (integerDerivativePrefixFactor p k size).natDegree ≤ p.natDegree :=
  (integerGcdTree_spec p.natDegree size (integerDerivativePrefixLeaf p k size)
    (integerDerivativePrefixLeaf_degree h k) h (p.natDegree.log2+1) 0).1

end RelativizedClasses
