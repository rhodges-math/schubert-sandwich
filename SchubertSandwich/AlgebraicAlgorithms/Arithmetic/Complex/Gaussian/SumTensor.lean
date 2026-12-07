import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.FactorBankRouting
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.QuadraticProjection

/-! # Three factors and a sign for each contribution to a Gaussian coefficient -/

namespace RelativizedClasses

open Finset
open scoped BigOperators

/-- The components of a Gaussian product use two scalar terms, each with
one coefficient from each factor and a real scaling word. -/
def gaussianSumFactor {R : Type*} [CommRing R] (half degree : ℕ)
    (left : ℕ → QuadraticAlgebra R (-1) 0) (right : ℕ → ℕ → QuadraticAlgebra R (-1) 0)
    (scale : ℕ → R) (imag : Bool) (out term factor : ℕ) : R :=
  let j := term % half
  let second := decide (half ≤ term)
  if factor = 0 then
    if j ≤ degree then if imag = false ∧ second = true then -1 else 1 else 0
  else if factor = 1 then PolynomialSystems.QuadraticComponents.component second (left j)
  else if factor = 2 then PolynomialSystems.QuadraticComponents.component (imag != second)
    (right j out)
  else if factor = 3 then scale j
  else 1

private theorem gaussianSumFactor_prod {R : Type*} [CommRing R] {half degree width : ℕ}
    (hwidth : 4 ≤ width)
    (left : ℕ → QuadraticAlgebra R (-1) 0) (right : ℕ → ℕ → QuadraticAlgebra R (-1) 0)
    (scale : ℕ → R) (imag : Bool) (out term : ℕ) :
    let j := term % half
    let second := decide (half ≤ term)
    (∏ k ∈ range width, gaussianSumFactor half degree left right scale imag out term k) =
      if j ≤ degree then
        (if imag = false ∧ second = true then -1 else 1) *
          PolynomialSystems.QuadraticComponents.component second (left j) *
          PolynomialSystems.QuadraticComponents.component (imag != second) (right j out) * scale j
      else 0 := by
  dsimp only
  have h := Finset.prod_subset (f := gaussianSumFactor half degree left right scale imag out term)
    (Finset.range_subset_range.mpr hwidth)
    (fun j _ hj => by
      have hj' : 4 ≤ j := le_of_not_gt (fun h => hj (mem_range.mpr h))
      simp only [gaussianSumFactor, ite_eq_right (by omega : j ≠ 0),
        ite_eq_right (by omega : j ≠ 1), ite_eq_right (by omega : j ≠ 2), ite_eq_right
          (by omega : j ≠ 3)])
  rw [← h]
  norm_num only [show (4 : ℕ) = 3 + 1 from rfl, Finset.prod_range_succ,
    show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl,
    Nat.reduceAdd, Finset.prod_range_one, gaussianSumFactor, Nat.reduceEqDiff, ite_false, ite_true]
  split
  · simp only [one_mul]
  · simp

/-- Summing the two coordinate banks recovers the requested Gaussian coefficient. -/
theorem sum_gaussianSumFactor {R : Type*} [CommRing R] {half degree width : ℕ}
    (hwidth : width = half + half) (hfour : 4 ≤ width) (hdeg : degree + 1 ≤ half)
    (left : ℕ → QuadraticAlgebra R (-1) 0) (right : ℕ → ℕ → QuadraticAlgebra R (-1) 0)
    (scale : ℕ → R) (imag : Bool) (out : ℕ) :
    (∑ term : Fin width, ∏ k ∈ range width, gaussianSumFactor half degree left right scale imag
      out term.val k) =
      PolynomialSystems.QuadraticComponents.component imag
        (∑ j ∈ range (degree + 1), algebraMap R (QuadraticAlgebra R (-1) 0) (scale j) *
          (left j * right j out)) := by
  let f := gaussianSumFactor half degree left right scale imag out
  have he := gaussianSumFactor_prod (half := half) (degree := degree) hfour left right
    scale imag out
  rw [Fin.sum_univ_eq_sum_range (fun term => ∏ k ∈ range width, f term k)]
  -- The exponent of the factor product stays fixed when the index sum is split.
  change (∑ j ∈ range width, ∏ k ∈ range width, f j k) = _
  conv_lhs =>
    arg 1
    rw [hwidth]
  rw [Finset.sum_range_add, ← Finset.sum_add_distrib, map_sum]
  calc
    _ = ∑ j ∈ range (degree + 1), ((∏ k ∈ range width, f j k) +
        ∏ k ∈ range width, f (half + j) k) := by
      apply (Finset.sum_subset (Finset.range_subset_range.mpr hdeg) _).symm
      intro j hj hn
      have hbelow := mem_range.mp hj
      have hgt : ¬ j ≤ degree := fun h => hn (mem_range.mpr (Nat.lt_succ_of_le h))
      have hm : (half + j) % half = j := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hbelow]
      simp only [f, he, Nat.mod_eq_of_lt hbelow, hm, ite_eq_right hgt, add_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hbelow := hj'.trans_le hdeg
      have hm : (half + j) % half = j := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hbelow]
      have hle : j ≤ degree := Nat.le_of_lt_succ hj'
      have hbefore : ¬ half ≤ j := Nat.not_le_of_gt hbelow
      have hafter : half ≤ half + j := Nat.le_add_right _ _
      cases imag <;>
        simp [f, he, Nat.mod_eq_of_lt hbelow, hm, hbefore, hafter, hle, QuadraticAlgebra.re_mul,
          QuadraticAlgebra.im_mul] <;> ring

end RelativizedClasses
