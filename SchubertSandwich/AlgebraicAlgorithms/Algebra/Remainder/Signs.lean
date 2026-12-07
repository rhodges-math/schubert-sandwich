import SchubertSandwich.PolynomialSystems.Elimination.SturmChain
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Recovering signs from monic remainder rows -/

namespace PolynomialSystems

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

private theorem leadingCoeff_smul_normalize {p : Polynomial K} (hp : p ≠ 0) :
    p.leadingCoeff • normalize p = p := by
  rw [normalize_apply, coe_normUnit_of_ne_zero hp, smul_eq_C_mul]
  calc
    _ = p * C (p.leadingCoeff * p.leadingCoeff⁻¹) := by rw [map_mul]; ac_rfl
    _ = p := by simp [leadingCoeff_ne_zero.mpr hp]

/-- The sign at each nonzero signed remainder is the sign of the remainder of the two monic
rows multiplied by the leading coefficient sign two positions earlier. -/
theorem signedRemainder_leadingCoeff_normalize {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0) :
    ((-p) % q).leadingCoeff =
      p.leadingCoeff * ((-(normalize p)) % (normalize q)).leadingCoeff := by
  have hnorm : normalize q = q * C q.leadingCoeff⁻¹ := by
    rw [normalize_apply, coe_normUnit_of_ne_zero hq]
  have he : (-p) % q = p.leadingCoeff • ((-(normalize p)) % (normalize q)) := by
    calc
      _ = (-p) %ₘ (normalize q) := by rw [Polynomial.mod_def, hnorm]
      _ = (p.leadingCoeff • (-(normalize p))) %ₘ (normalize q) := by
        rw [smul_neg, leadingCoeff_smul_normalize hp]
      _ = _ := by rw [smul_modByMonic, modByMonic_eq_mod _ (monic_normalize hq)]
  rw [he, smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C]

/-- The leading coefficient of the third row is obtained from the two monic
rows and the signed leading coefficient of the first row. -/
theorem sturmSeq_triple_leadingCoeff_normalize {p q : Polynomial K}
    (pre tail : List (Polynomial K)) (a b c : Polynomial K)
    (h : sturmSeq p q = pre ++ (a :: b :: c :: tail)) :
    c.leadingCoeff = a.leadingCoeff * ((-(normalize a)) % (normalize b)).leadingCoeff := by
  have ha : a ≠ 0 := ne_zero_of_mem_sturmSeq (by rw [h]; simp)
  have hb : b ≠ 0 := ne_zero_of_mem_sturmSeq (by rw [h]; simp)
  have he := congrArg Polynomial.leadingCoeff (sturmSeq_triple_eq_remainder pre tail a b c h)
  exact he.trans (signedRemainder_leadingCoeff_normalize ha hb)

/-- A recurrence multiplying by a local factor every second index can be read
as two independent prefix products, one starting at each parity. -/
theorem twoStep_mul_eq_prefixProduct {A : Type*} [CommMonoid A] (value factor : ℕ → A)
    {length : ℕ} (hstep : ∀ i, i + 2 < length → value (i + 2) = value i * factor i)
    (j n : ℕ) (hbound : 2 * n + j < length) :
    value (2 * n + j) = value j * ∏ i ∈ Finset.range n, factor (2 * i + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlast : 2 * n + j + 2 < length := by omega
    have hprev : 2 * n + j < length := by omega
    rw [show 2 * (n + 1) + j = 2 * n + j + 2 by omega, hstep _ hlast, ih hprev,
      Finset.prod_range_succ, mul_assoc]

end PolynomialSystems
