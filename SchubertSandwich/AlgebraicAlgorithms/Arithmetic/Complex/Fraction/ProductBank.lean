import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.Sum
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionEncoding
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.QuadraticProjection

/-! # Parallel denominator clearing for two coordinate sums -/

namespace PolynomialSystems

open Finset
open scoped BigOperators

/-- Replace one factor of a denominator product with the selected numerator. -/
theorem product_replaceFactor {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (base : ι → M) (i : ι) (a : M) :
    (∏ j, if j = i then a else base j) = a * (∏ j ∈ univ.erase i, base j) := by
  let f := fun j => if j = i then a else base j
  have h := (Finset.mul_prod_erase univ f (Finset.mem_univ i)).symm
  change (∏ j, f j) = _
  rw [h, show f i = a by simp [f]]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact ite_eq_right (Finset.ne_of_mem_erase hj)

/-- Numerator sums use one row per summand in a rectangular product bank. -/
theorem fractionSumNumerator_eq_bank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (numerator : ι → ℤ) (denominator : ι → ℕ) :
    fractionSumNumerator numerator denominator =
      ∑ i, ∏ j, if j = i then numerator i else (denominator j : ℤ) := by
  unfold fractionSumNumerator
  exact Finset.sum_congr rfl (fun i _ => (product_replaceFactor _ i _).symm)

namespace GaussianFraction

/-- Use one denominator product and one numerator row for each summand and component. -/
def sumBank {ι : Type*} [Fintype ι] [DecidableEq ι] (args : ι → GaussianFraction)
    : GaussianFraction :=
  ⟨fractionSumNumerator (fun i => (args i).real) (fun i => (args i).denominator),
    fractionSumNumerator (fun i => (args i).imag) (fun i => (args i).denominator),
    fractionSumDenominator (fun i => (args i).denominator),
    Finset.prod_pos (fun i _ => (args i).denominator_pos)⟩

/-- Both rows represent the exact field sum. -/
theorem value_sumBank {ι : Type*} [Fintype ι] [DecidableEq ι] (args : ι → GaussianFraction) :
    (sumBank args).value = ∑ i, (args i).value := by
  apply QuadraticAlgebra.ext
  · change (fractionSumNumerator (fun i => (args i).real) (fun i => (args i).denominator) : ℚ) /
      fractionSumDenominator (fun i => (args i).denominator) = _
    rw [fractionSum_eq _ _ (fun i => (args i).denominator_pos),
      PolynomialSystems.QuadraticComponents.re_finsetSum]
    rfl
  · change (fractionSumNumerator (fun i => (args i).imag) (fun i => (args i).denominator) : ℚ) /
      fractionSumDenominator (fun i => (args i).denominator) = _
    rw [fractionSum_eq _ _ (fun i => (args i).denominator_pos),
      PolynomialSystems.QuadraticComponents.im_finsetSum]
    rfl

private theorem natAbs_real_cast (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- All rows fit a fixed polynomial envelope in the bank length and input width. -/
theorem fits_sumBank {ι : Type*} [Fintype ι] [DecidableEq ι] {args : ι → GaussianFraction}
    {width : ℕ} (h : ∀ i, (args i).Fits width) :
    (sumBank args).Fits (Fintype.card ι + width * (Fintype.card ι + 1) + 1) := by
  let n := Fintype.card ι
  let w := n + width * (n + 1)
  have hnum (pick : GaussianFraction → ℤ)
      (hp : ∀ x, (pick x).natAbs ≤ x.real.natAbs + x.imag.natAbs) :
      let a := fractionSumNumerator (fun i => pick (args i)) (fun i => (args i).denominator)
      a.natAbs ≤ 2 ^ w := by
    let a := fractionSumNumerator (fun i => pick (args i)) (fun i => (args i).denominator)
    have hs := (fractionSum_magnitude (fun i => pick (args i)) (fun i => (args i).denominator)
      width (fun i => by
        rw [← natAbs_real_cast]
        exact_mod_cast (hp (args i)).trans (h i).1)
      (fun i => by exact_mod_cast (h i).2)).2
    change |(a : ℝ)| ≤ (2 : ℝ) ^ w at hs
    rw [← natAbs_real_cast] at hs
    change a.natAbs ≤ _
    exact_mod_cast hs
  have hr := hnum GaussianFraction.real (fun x => Nat.le_add_right _ _)
  have hi := hnum GaussianFraction.imag (fun x => Nat.le_add_left _ _)
  have hd := (fractionSum_magnitude (fun i => (args i).real) (fun i => (args i).denominator)
    width (fun i => by
      rw [← natAbs_real_cast]
      exact_mod_cast (Nat.le_add_right (args i).real.natAbs (args i).imag.natAbs).trans (h i).1)
    (fun i => by exact_mod_cast (h i).2)).1
  have hd' : (sumBank args).denominator ≤ 2 ^ (width * n) := by
    change fractionSumDenominator _ ≤ 2 ^ (width * n)
    exact_mod_cast hd
  change (sumBank args).Fits (w + 1)
  constructor
  · rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add hr hi
  · apply hd'.trans
    apply Nat.pow_le_pow_right (by decide)
    dsimp [w]
    rw [Nat.mul_add]
    omega

end GaussianFraction

end PolynomialSystems
