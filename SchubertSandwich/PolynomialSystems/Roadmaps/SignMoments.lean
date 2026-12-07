import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.SignVariations

/-! # Recovering sign counts from sign moments

Each ternary sign indicator is a quadratic polynomial in the evaluated
sign, after multiplication by two. Multiplying these identities gives
the linear system relating sign-pattern counts to signed root sums.
-/

namespace PolynomialSystems

open Finset

/-- The integer represented by a sign. -/
def signedInteger (s : SignType) : ℤ :=
  if s = 0 then 0 else if s < 0 then -1 else 1

/-- Coefficient of twice the indicator of the given sign. -/
def indicatorCoefficient (s : SignType) (e : Fin 3) : ℤ :=
  if s = 0 then
    if e = 0 then 2 else if e = 2 then -2 else 0
  else if e = 2 then 1 else if e = 1 then signedInteger s else 0

private theorem sum_indicatorCoefficient_mul_pow (s t : SignType) :
    (∑ e : Fin 3, indicatorCoefficient s e * (signedInteger t) ^ e.val) =
      if s = t then 2 else 0 := by
  cases s <;> cases t <;> decide

/-- An integer sign moment of the given sample for a vector of exponents
in the set `{0,1,2}`. -/
def signMoment {ι X : Type*} [Fintype ι] (points : Finset X) (signs : X → ι → SignType)
    (power : ι → Fin 3) : ℤ :=
  ∑ x ∈ points, ∏ i, (signedInteger (signs x i)) ^ (power i).val

private theorem product_indicator {ι : Type*} [Fintype ι] (pattern observed : ι → SignType)
    [DecidableEq (ι → SignType)] :
    (∏ i, if pattern i = observed i then (2 : ℤ) else 0) =
      if pattern = observed then 2 ^ Fintype.card ι else 0 := by
  split_ifs with heq
  · simp [heq, Finset.prod_const]
  · obtain ⟨i, hi⟩ := not_forall.mp (fun h => heq (funext h))
    exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- Every sign-pattern count, scaled by two to the number of coordinates,
is an explicit integer linear combination of the sign moments. -/
theorem scaled_sign_count_eq_signMoments {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (points : Finset X) (signs : X → ι → SignType) (pattern : ι → SignType)
    [DecidableEq (ι → SignType)] :
    2 ^ Fintype.card ι * ((points.filter fun x => signs x = pattern).card : ℤ) =
      ∑ power : ι → Fin 3, (∏ i, indicatorCoefficient (pattern i) (power i)) *
        signMoment points signs power := by
  classical
  have hp (x : X) :
      (if signs x = pattern then (2 : ℤ) ^ Fintype.card ι else 0) =
        ∑ power : ι → Fin 3, (∏ i, indicatorCoefficient (pattern i) (power i)) *
          ∏ i, (signedInteger (signs x i)) ^ (power i).val := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i : ι => fun e : Fin 3 =>
      indicatorCoefficient (pattern i) e * (signedInteger (signs x i)) ^ e.val)]
    simp_rw [sum_indicatorCoefficient_mul_pow]
    rw [product_indicator]
    simp [eq_comm]
  unfold signMoment
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← hp, ← Finset.sum_filter]
  simp [Finset.sum_const, mul_comm]

end PolynomialSystems
