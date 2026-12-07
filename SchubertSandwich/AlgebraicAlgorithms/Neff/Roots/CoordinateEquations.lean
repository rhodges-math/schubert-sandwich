
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Coordinate equations for complex roots -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial ComplexConjugate

/-- The retained coordinate when eliminating one coordinate from an integer polynomial. -/
inductive RootCoordinate
  | real
  | imag
  deriving DecidableEq

namespace RootCoordinate

/-- The exponent of the eliminated variable in a term of `X^(j-k) Y^k`. -/
def outerDegree (coord : RootCoordinate) (j k : ℕ) : ℕ :=
  match coord with
  | .real => k
  | .imag => j - k

/-- The exponent of the retained variable. -/
def innerDegree (coord : RootCoordinate) (j k : ℕ) : ℕ :=
  match coord with
  | .real => j - k
  | .imag => k

/-- Interpret the retained and eliminated values as the real and imaginary coordinates. -/
def coordinates (coord : RootCoordinate) (a b : ℂ) : ℂ × ℂ :=
  match coord with
  | .real => (a, b)
  | .imag => (b, a)

end RootCoordinate

private def imaginaryUnit : GaussianInt := ⟨0, 1⟩

private def component (imag : Bool) (z : GaussianInt) : ℤ :=
  if imag then z.im else z.re

/-- One of the two integer equations obtained by expanding the real and imaginary
coefficients of `p(X + iY)`. -/
noncomputable def rootCoordinateEquation (p : ℤ[X]) (n : ℕ) (coord : RootCoordinate)
    (imag : Bool) : (ℤ[X])[X] :=
  ∑ j ∈ range (n + 1), ∑ k ∈ range (j + 1),
    monomial (coord.outerDegree j k)
      (monomial (coord.innerDegree j k)
        (p.coeff j * j.choose k * component imag (imaginaryUnit ^ k)))

/-- Evaluation of the retained coordinate leaves a polynomial in the eliminated coordinate. -/
noncomputable def specializeCoordinate (a : ℂ) : (ℤ[X])[X] →+* ℂ[X] :=
  mapRingHom (eval₂RingHom (Int.castRingHom ℂ) a)

private theorem eval_specializeCoordinate (p : ℤ[X]) (n : ℕ) (coord : RootCoordinate)
    (imag : Bool) (a b : ℂ) :
    (specializeCoordinate a (rootCoordinateEquation p n coord imag)).eval b =
      ∑ j ∈ range (n + 1), ∑ k ∈ range (j + 1),
        ((p.coeff j : ℂ) * (j.choose k : ℂ) * (component imag (imaginaryUnit ^ k) : ℂ)) *
          a ^ coord.innerDegree j k * b ^ coord.outerDegree j k := by
  simp only [specializeCoordinate, rootCoordinateEquation, coe_mapRingHom, Polynomial.map_sum,
    eval_finsetSum, map_monomial, eval_monomial, coe_eval₂RingHom, eval₂_monomial,
    map_mul, Int.coe_castRingHom, Int.cast_natCast]

private theorem gaussian_unit_pow_sum (k : ℕ) (conjugate : Bool) :
    (component false (imaginaryUnit ^ k) : ℂ) +
        (component true (imaginaryUnit ^ k) : ℂ) * (if conjugate then -Complex.I else Complex.I) =
      (if conjugate then -Complex.I else Complex.I) ^ k := by
  have hunit : GaussianInt.toComplex imaginaryUnit = Complex.I := by
    simp [imaginaryUnit, GaussianInt.toComplex_def]
  have h := GaussianInt.toComplex_def (imaginaryUnit ^ k)
  change GaussianInt.toComplex (imaginaryUnit ^ k) =
    (component false (imaginaryUnit ^ k) : ℂ) +
      (component true (imaginaryUnit ^ k) : ℂ) * Complex.I at h
  rw [map_pow, hunit] at h
  cases conjugate
  · exact h.symm
  · simpa only [Bool.true_eq, ite_true, map_pow, Complex.conj_I, map_add, map_mul, map_intCast]
      using congrArg (starRingEnd ℂ) h.symm

/-- Over the complex numbers the two equations combine to either evaluation of the original
polynomial at the two points (X+iY) and (X-iY). -/
theorem rootCoordinateEquation_combine (p : ℤ[X]) (n : ℕ) (hn : p.natDegree ≤ n)
    (coord : RootCoordinate) (a b : ℂ) (conjugate : Bool) :
    let i := if conjugate then -Complex.I else Complex.I
    let (x, y) := coord.coordinates a b
    (specializeCoordinate a (rootCoordinateEquation p n coord false)).eval b +
        (specializeCoordinate a (rootCoordinateEquation p n coord true)).eval b * i =
      p.eval₂ (Int.castRingHom ℂ) (x + i * y) := by
  dsimp only
  let i := if conjugate then -Complex.I else Complex.I
  change _ + _ * i = p.eval₂ _ ((coord.coordinates a b).1 + i * (coord.coordinates a b).2)
  simp only [eval_specializeCoordinate, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn)]
  apply Finset.sum_congr rfl
  intro j _
  rw [add_comm (coord.coordinates a b).1, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, Int.coe_castRingHom]
  rw [show i ^ k = _ from (gaussian_unit_pow_sum k conjugate).symm]
  cases coord <;> simp only [RootCoordinate.innerDegree, RootCoordinate.outerDegree,
    RootCoordinate.coordinates, i] <;> ring

/-- Each equation has degree at most the degree bound used to expand the source. -/
theorem rootCoordinateEquation_natDegree_le (p : ℤ[X]) (n : ℕ)
    (coord : RootCoordinate) (imag : Bool) :
    (rootCoordinateEquation p n coord imag).natDegree ≤ n := by
  unfold rootCoordinateEquation
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hkj := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  refine natDegree_monomial_le _ |>.trans ?_
  cases coord
  · exact hkj.trans hjn
  · exact (Nat.sub_le j k).trans hjn

private theorem rootCoordinateEquation_top (p : ℤ[X]) (n : ℕ)
    (coord : RootCoordinate) (imag : Bool) :
    (rootCoordinateEquation p n coord imag).coeff n =
      C (p.coeff n * component imag (imaginaryUnit ^ (if coord = .real then n else 0))) := by
  unfold rootCoordinateEquation
  simp only [finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · let k₀ := if coord = .real then n else 0
    rw [Finset.sum_eq_single k₀]
    · cases coord <;> simp [k₀, RootCoordinate.outerDegree, RootCoordinate.innerDegree]
    · intro k hk hk0
      have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [coeff_monomial, ite_eq_right]
      cases coord
      · simp [k₀] at hk0
        exact hk0
      · simp [k₀] at hk0
        change n - k ≠ n
        omega
    · intro hk0
      exfalso
      apply hk0
      cases coord <;> simp [k₀]
  · intro j hj hjn
    apply Finset.sum_eq_zero
    intro k hk
    have hjbound := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hkbound := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [coeff_monomial, ite_eq_right]
    cases coord
    · change k ≠ n
      omega
    · change j - k ≠ n
      omega
  · simp

/-- Specialization cannot increase the degree of either elimination equation. -/
theorem specializeCoordinate_natDegree_le (p : ℤ[X]) (n : ℕ)
    (coord : RootCoordinate) (imag : Bool) (a : ℂ) :
    (specializeCoordinate a (rootCoordinateEquation p n coord imag)).natDegree ≤ n :=
  natDegree_map_le.trans (rootCoordinateEquation_natDegree_le p n coord imag)

/-- The leading coefficient provides a full-degree equation for every specialization. -/
theorem specializeCoordinate_fullDegree (p : ℤ[X]) (n : ℕ) (hp : p.coeff n ≠ 0)
    (coord : RootCoordinate) (a : ℂ) :
    (specializeCoordinate a (rootCoordinateEquation p n coord false)).natDegree = n ∨
      (specializeCoordinate a (rootCoordinateEquation p n coord true)).natDegree = n := by
  let k := if coord = .real then n else 0
  have hcases : component false (imaginaryUnit ^ k) ≠ 0 ∨
      component true (imaginaryUnit ^ k) ≠ 0 := by
    by_contra! h
    have hi := gaussian_unit_pow_sum k false
    simp [h.1, h.2] at hi
    exact pow_ne_zero k Complex.I_ne_zero hi.symm
  have hfull (imag : Bool) (h : component imag (imaginaryUnit ^ k) ≠ 0) :
      (specializeCoordinate a (rootCoordinateEquation p n coord imag)).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (specializeCoordinate_natDegree_le p n coord imag a)
    change ((rootCoordinateEquation p n coord imag).map _).coeff n ≠ 0
    rw [coeff_map, rootCoordinateEquation_top, coe_eval₂RingHom, eval₂_C, Int.coe_castRingHom]
    change ((p.coeff n * component imag (imaginaryUnit ^ k) : ℤ) : ℂ) ≠ 0
    exact_mod_cast mul_ne_zero hp h
  exact hcases.imp (hfull false) (hfull true)


private theorem abs_gaussian_component_unit (imag : Bool) (k : ℕ) :
    |((component imag (imaginaryUnit ^ k) : ℤ) : ℝ)| ≤ 1 := by
  let z := GaussianInt.toComplex (imaginaryUnit ^ k)
  have hunit : GaussianInt.toComplex imaginaryUnit = Complex.I := by
    simp [imaginaryUnit, GaussianInt.toComplex_def]
  have hz : ‖z‖ = 1 := by simp [z, map_pow, hunit, norm_pow]
  have hdef : z = ((imaginaryUnit ^ k).re : ℂ) + ((imaginaryUnit ^ k).im : ℂ) * Complex.I :=
    GaussianInt.toComplex_def _
  cases imag
  · have h := (Complex.abs_re_le_norm z).trans_eq hz
    rw [hdef] at h
    simpa only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, component, ite_false,
      Bool.false_eq_true] using h
  · have h := (Complex.abs_im_le_norm z).trans_eq hz
    rw [hdef] at h
    simpa only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_add, add_zero, mul_one, component,
        ite_true] using h

/-- The two-dimensional expansion has coefficient growth bounded by the
number of expanded terms and the largest binomial coefficient. -/
theorem rootCoordinateEquation_coeff_abs_le (p : ℤ[X]) (n : ℕ) (coord : RootCoordinate)
    (imag : Bool) {height : ℝ} (hh : 0 ≤ height)
    (hcoeff : ∀ j ≤ n, |(p.coeff j : ℝ)| ≤ height) (outer inner : ℕ) :
    |((((rootCoordinateEquation p n coord imag).coeff outer).coeff inner : ℤ) : ℝ)| ≤
      (n + 1 : ℝ) ^ 2 * (height * 2 ^ n) := by
  simp only [rootCoordinateEquation, finsetSum_coeff, Int.cast_sum]
  have hterm (j k : ℕ) (hj : j ≤ n) :
      |(((monomial (coord.outerDegree j k)
        (monomial (coord.innerDegree j k)
          (p.coeff j * j.choose k * component imag (imaginaryUnit ^ k)))).coeff outer).coeff
            inner : ℝ)|
        ≤ height * 2 ^ n := by
    rw [coeff_monomial]
    split_ifs
    · rw [coeff_monomial]
      split_ifs
      · push_cast
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j.choose k : ℝ))]
        have hchoose : (j.choose k : ℝ) ≤ 2 ^ n := by
          exact_mod_cast calc
            j.choose k ≤ 2 ^ j := Nat.choose_le_two_pow _ _
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hj
        have h := mul_le_mul (hcoeff j hj) hchoose (by positivity) hh
        have h' := mul_le_mul h (abs_gaussian_component_unit imag k) (abs_nonneg _) (by positivity)
        simpa using h'
      · simp [hh]
    · simp [hh]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (n + 1), (n + 1 : ℝ) * (height * 2 ^ n) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _k ∈ range (j + 1), height * (2 : ℝ) ^ n := by
          apply Finset.sum_le_sum
          intro k hk
          exact hterm j k hj'
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
          have h : (j : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (Nat.succ_le_succ hj')
          exact mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by simp [pow_two, mul_assoc]

end PolynomialSystems
