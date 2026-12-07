import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveLinear
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! # Projection by the first nonzero coefficient in an unwanted coordinate -/

namespace PolynomialSystems

open MvPolynomial
open scoped Classical

variable {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι]

/-- The first-coordinate polynomial of a linear form exposes its linear coefficient
and its remaining coordinates. -/
theorem optionEquivLeft_projectiveLinear (v : Option σ → K) :
    optionEquivLeft K σ (projectiveLinear v) =
      Polynomial.C (C (v none)) * Polynomial.X + Polynomial.C (projectiveLinear (v ∘ some)) := by
  rw [projectiveLinear, Fintype.sum_option]
  simp only [map_add, map_mul, map_sum, optionEquivLeft_C, optionEquivLeft_X_some,
    optionEquivLeft_X_none, projectiveLinear, Function.comp_apply]

/-- Dropping a coordinate discards exactly the factors supported on that coordinate.
The remaining projected forms appear, with multiplicities, in the first nonzero
coefficient in that coordinate. -/
theorem first_coefficient_projectiveProduct (v : ι → Option σ → K) (hv : ∀ i, v i ≠ 0)
    {a : K} (ha : a ≠ 0) :
    let B := Finset.univ.filter (fun i => v i ∘ some = 0)
    let p := optionEquivLeft K σ (C a * ∏ i, projectiveLinear (v i))
    p ≠ 0 ∧ p.natTrailingDegree = B.card ∧
      p.coeff B.card = C (a * ∏ i ∈ B, v i none) *
        ∏ i ∈ Finset.univ.filter (fun i => v i ∘ some ≠ 0), projectiveLinear (v i ∘ some) := by
  classical
  let B := Finset.univ.filter (fun i => v i ∘ some = 0)
  let p := optionEquivLeft K σ (C a * ∏ i, projectiveLinear (v i))
  let t := fun i => optionEquivLeft K σ (projectiveLinear (v i))
  let q := Polynomial.C (C (a * ∏ i ∈ B, v i none)) *
    ∏ i ∈ Finset.univ.filter (fun i => v i ∘ some ≠ 0), t i
  have hzero : projectiveLinear (0 : σ → K) = 0 := by simp [projectiveLinear]
  have hpart : (∏ i ∈ B, t i) =
      Polynomial.C (C (∏ i ∈ B, v i none)) * Polynomial.X ^ B.card := by
    calc
      _ = ∏ i ∈ B, Polynomial.C (C (v i none)) * Polynomial.X := by
        apply Finset.prod_congr rfl
        intro i hi
        have he := (Finset.mem_filter.mp hi).2
        simp only [t, optionEquivLeft_projectiveLinear, he, hzero, map_zero, add_zero]
      _ = _ := by rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod, Finset.prod_const]
  have hfactor : p = Polynomial.X ^ B.card * q := by
    dsimp only [p]
    rw [map_mul, optionEquivLeft_C, map_prod]
    change Polynomial.C (C a) * (∏ i, t i) = _
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun i => v i ∘ some = 0), hpart]
    dsimp only [q]
    rw [map_mul, map_mul]
    ac_rfl
  have hB (i : ι) (hi : i ∈ B) : v i none ≠ 0 := by
    intro he
    apply hv i
    funext j
    cases j with
    | none => exact he
    | some j => exact congrFun (Finset.mem_filter.mp hi).2 j
  have hcoeff : q.coeff 0 = C (a * ∏ i ∈ B, v i none) *
      ∏ i ∈ Finset.univ.filter (fun i => v i ∘ some ≠ 0), projectiveLinear (v i ∘ some) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, t,
      optionEquivLeft_projectiveLinear, Polynomial.eval_add, Polynomial.eval_X, mul_zero, zero_add]
  have hn : q.coeff 0 ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr hB)))
      (Finset.prod_ne_zero_iff.mpr fun i hi => projectiveLinear_ne_zero (Finset.mem_filter.mp hi).2)
  have hpc : p.coeff B.card = q.coeff 0 := by
    rw [hfactor]
    simpa only [zero_add] using Polynomial.coeff_X_pow_mul q B.card 0
  have hp : p ≠ 0 := fun he => hn (by rw [← hpc, he, Polynomial.coeff_zero])
  refine ⟨hp, ?_, hpc.trans hcoeff⟩
  apply Nat.le_antisymm
  · by_contra! h
    exact hn (hpc.symm.trans (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h))
  · by_contra! h
    change p.natTrailingDegree < B.card at h
    have hdvd : Polynomial.X ^ B.card ∣ p := ⟨q, hfactor⟩
    exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp) (Polynomial.X_pow_dvd_iff.mp hdvd _ h)

end PolynomialSystems
