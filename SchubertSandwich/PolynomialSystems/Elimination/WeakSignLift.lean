import SchubertSandwich.PolynomialSystems.Elimination.Homogenization
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Sign.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # A weak-inequality lift for simultaneous strict sign conditions -/

namespace PolynomialSystems

open MvPolynomial
open scoped Classical

/-- The three lifted tests of a single original sign, in the order `z`, `t z - 1`,
and `t z + 1`. -/
def weakSignCondition (t z : ℝ) : SignType → Prop
  | .neg => z ≤ 0 ∧ t * z - 1 ≤ 0 ∧ t * z + 1 ≤ 0
  | .zero => z = 0 ∧ t * z - 1 ≤ 0 ∧ 0 ≤ t * z + 1
  | .pos => 0 ≤ z ∧ 0 ≤ t * z - 1 ∧ 0 ≤ t * z + 1

/-- A lift parameter at least one makes the weak conditions imply the original sign. -/
theorem sign_of_weakCondition {t z : ℝ} {sgn : SignType} (ht : 1 ≤ t)
    (h : weakSignCondition t z sgn) : SignType.sign z = sgn := by
  cases sgn with
  | neg =>
    change SignType.sign z = -1
    apply sign_eq_neg_one_iff.mpr
    have hz : t * z < 0 := by have := h.2.2; linarith
    exact neg_of_mul_neg_right hz (by linarith)
  | zero => exact sign_eq_zero_iff.mpr h.1
  | pos =>
    change SignType.sign z = 1
    apply sign_eq_one_iff.mpr
    have hz : 0 < t * z := by have := h.2.1; linarith
    exact pos_of_mul_pos_right hz (by linarith)

/-- One common positive lift parameter realizes a finite sign vector by weak tests. -/
theorem exists_weakConditions_of_signs {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    ∃ t ≥ (1 : ℝ), ∀ i, weakSignCondition t (z i) (SignType.sign (z i)) := by
  let t := 1 + ∑ i, (|z i|)⁻¹
  have ht : 1 ≤ t := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => inv_nonneg.mpr
    (abs_nonneg _))
  have hp (i : ι) (hi : z i ≠ 0) : 1 ≤ t * |z i| := by
    have h : (|z i|)⁻¹ ≤ ∑ j, (|z j|)⁻¹ :=
      Finset.single_le_sum (f := fun j => (|z j|)⁻¹)
        (fun j _ => inv_nonneg.mpr (abs_nonneg (z j))) (Finset.mem_univ i)
    have h' : (|z i|)⁻¹ ≤ t := h.trans (le_add_of_nonneg_left zero_le_one)
    have hmul := mul_le_mul_of_nonneg_right h' (abs_nonneg (z i))
    rwa [inv_mul_cancel₀ (abs_ne_zero.mpr hi)] at hmul
  refine ⟨t, ht, fun i => ?_⟩
  rcases lt_trichotomy (z i) 0 with h | h | h
  · have hs : SignType.sign (z i) = SignType.neg := sign_eq_neg_one_iff.mpr h
    rw [hs]
    have ih := hp i h.ne
    rw [abs_of_neg h, mul_neg] at ih
    change z i ≤ 0 ∧ t * z i - 1 ≤ 0 ∧ t * z i + 1 ≤ 0
    exact ⟨h.le, by linarith, by linarith⟩
  · simp [h, weakSignCondition]
  · have hs : SignType.sign (z i) = SignType.pos := sign_eq_one_iff.mpr h
    rw [hs]
    have ih := hp i h.ne'
    rw [abs_of_nonneg h.le] at ih
    change 0 ≤ z i ∧ 0 ≤ t * z i - 1 ∧ 0 ≤ t * z i + 1
    exact ⟨h.le, by linarith, by linarith⟩

/-- The lifted polynomials have the three claimed weak-test values. -/
theorem aeval_weakSignLift_coordinates {σ : Type*} (g : MvPolynomial σ ℝ) (t : ℝ) (x : σ → ℝ) :
    let q := rename some g
    (aeval (projectiveLift t x) q = aeval x g) ∧
    (aeval (projectiveLift t x) (X none * q - 1) = t * aeval x g - 1) ∧
    (aeval (projectiveLift t x) (X none * q + 1) = t * aeval x g + 1) := by
  let q := rename some g
  have hq : aeval (projectiveLift t x) q = aeval x g := by
    rw [show q = rename some g from rfl, aeval_rename]
    rfl
  exact ⟨hq, by rw [map_sub, map_mul, aeval_X, projectiveLift_none, hq, map_one],
    by rw [map_add, map_mul, aeval_X, projectiveLift_none, hq, map_one]⟩

end PolynomialSystems
