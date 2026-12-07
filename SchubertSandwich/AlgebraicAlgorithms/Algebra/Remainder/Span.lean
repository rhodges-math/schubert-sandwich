import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

/-! # Degree bounds characterize a signed remainder row -/

namespace PolynomialSystems

open Polynomial

variable {K : Type*} [Field K]

private theorem natDegree_eq_of_add_le_of_lt_left {p q : Polynomial K} {j : ℕ}
    (hle : (p + q).natDegree ≤ j) (hlt : j < p.natDegree) :
    p.natDegree = q.natDegree := by
  rcases lt_trichotomy p.natDegree q.natDegree with h | h | h
  · rw [natDegree_add_eq_right_of_natDegree_lt h] at hle
    omega
  · exact h
  · rw [natDegree_add_eq_left_of_natDegree_lt h] at hle
    omega

/-- In the basis of two consecutive remainders, low-degree output and low degree
of its second original coefficient force the coefficient of the older row to vanish. -/
theorem remainder_left_multiplier_eq_zero {older current firstCoeff secondCoeff u v : Polynomial K}
    {m j : ℕ} (hold : older ≠ 0) (hcur : current ≠ 0) (hsecond : secondCoeff ≠ 0)
    (hdegrees : older.natDegree + secondCoeff.natDegree = m)
    (hcoeffs : firstCoeff.degree < secondCoeff.degree)
    (hcj : current.natDegree ≤ j) (hjo : j < older.natDegree)
    (hout : (u * older + v * current).natDegree ≤ j)
    (hbound : (u * firstCoeff + v * secondCoeff).degree < (m - j : ℕ)) : u = 0 := by
  by_contra hu
  have hv : v ≠ 0 := by
    intro hv
    simp only [hv, zero_mul, add_zero, natDegree_mul hu hold] at hout
    omega
  have hcancel : u.natDegree + older.natDegree = v.natDegree + current.natDegree := by
    have hlt : j < (u * older).natDegree := by rw [natDegree_mul hu hold]; omega
    simpa only [natDegree_mul hu hold, natDegree_mul hv hcur] using
      natDegree_eq_of_add_le_of_lt_left hout hlt
  have hcoeffDegree : (u * firstCoeff + v * secondCoeff).natDegree =
      v.natDegree + secondCoeff.natDegree := by
    by_cases hzero : firstCoeff = 0
    · simp only [hzero, mul_zero, zero_add, natDegree_mul hv hsecond]
    · have hfirst := natDegree_lt_natDegree hzero hcoeffs
      have hlt : (u * firstCoeff).natDegree < (v * secondCoeff).natDegree := by
        rw [natDegree_mul hu hzero, natDegree_mul hv hsecond]
        omega
      rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_mul hv hsecond]
  have hpos : 0 < (u * firstCoeff + v * secondCoeff).natDegree := by
    rw [hcoeffDegree]
    omega
  have hne : u * firstCoeff + v * secondCoeff ≠ 0 := fun hz => by simp [hz] at hpos
  have hlt : (u * firstCoeff + v * secondCoeff).natDegree < m - j :=
    (natDegree_lt_iff_degree_lt hne).mpr hbound
  omega

/-- A unimodular pair of remainder rows gives unique new multipliers for any
original coefficient pair. The signed division update preserves the determinant. -/
theorem remainder_matrix_step {P Q a b c d k : Polynomial K}
    (hdet : a * d - b * c = 1) :
    c * (k * d - b) - d * (k * c - a) = 1 ∧
      (k * c - a) * P + (k * d - b) * Q = k * (c * P + d * Q) - (a * P + b * Q) := by
  constructor
  · convert hdet using 1
    ring
  · ring

/-- The adjugate recovers the original coefficient pair from the coordinates
in a determinant-one pair of polynomial rows. -/
theorem remainder_matrix_inverse {a b c d s t : Polynomial K}
    (hdet : a * d - b * c = 1) :
    (s * d - t * c) * a + (t * a - s * b) * c = s ∧
      (s * d - t * c) * b + (t * a - s * b) * d = t := by
  constructor
  · calc
      _ = s * (a * d - b * c) := by ring
      _ = s := by rw [hdet, mul_one]
  · calc
      _ = t * (a * d - b * c) := by ring
      _ = t := by rw [hdet, mul_one]

/-- A signed division update increases the degree of the second coefficient
by exactly the difference of the two remainder degrees. -/
theorem remainder_second_degree_step {older current firstCoeff secondCoeff : Polynomial K}
    (hold : older ≠ 0) (hcur : current ≠ 0) (hcoef : secondCoeff ≠ 0)
    (hdeg : current.natDegree < older.natDegree) (hcoeff : firstCoeff.degree < secondCoeff.degree) :
    (older / current * secondCoeff - firstCoeff).natDegree + current.natDegree =
      older.natDegree + secondCoeff.natDegree := by
  have hq : older / current ≠ 0 := fun hz =>
    (not_lt_of_ge (degree_lt_degree hdeg).le) ((Polynomial.div_eq_zero_iff hcur).mp hz)
  have hsum := degree_add_div hcur (degree_lt_degree hdeg).le
  rw [degree_eq_natDegree hcur, degree_eq_natDegree hq, degree_eq_natDegree hold] at hsum
  have hsumNat : current.natDegree + (older / current).natDegree = older.natDegree :=
    WithBot.coe_eq_coe.mp hsum
  have hmul : (older / current * secondCoeff).natDegree =
      (older / current).natDegree + secondCoeff.natDegree := natDegree_mul hq hcoef
  have hsub : (older / current * secondCoeff - firstCoeff).natDegree =
      (older / current * secondCoeff).natDegree := by
    by_cases hz : firstCoeff = 0
    · simp only [hz, sub_zero]
    · have hc := natDegree_lt_natDegree hz hcoeff
      have hlt : (-firstCoeff).natDegree < (older / current * secondCoeff).natDegree := by
        rw [natDegree_neg, hmul]
        omega
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt hlt]
  rw [hsub, hmul]
  omega

end PolynomialSystems
