
import SchubertSandwich.PolynomialSystems.Elimination.SturmChain
import Mathlib.Algebra.Polynomial.RingDivision

/-! # Signed leading coefficients from the normalized remainder rows -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

private theorem normalize_eq_invLeadingCoeff_mul {p : K[X]} (hp : p ≠ 0) :
    normalize p = p * C p.leadingCoeff⁻¹ := by
  have h := (monic_normalize hp).leadingCoeff
  rw [normalize_apply, Polynomial.coe_normUnit, leadingCoeff_mul, leadingCoeff_C] at h
  have he : (↑(normUnit p.leadingCoeff) : K) = p.leadingCoeff⁻¹ :=
    (inv_eq_of_mul_eq_one_right h).symm
  rw [normalize_apply, Polynomial.coe_normUnit, he]

/-- Denormalize a nonzero polynomial by its original leading coefficient. -/
theorem polynomial_eq_leadingCoeff_mul_normalize {p : K[X]} (hp : p ≠ 0) :
    p = C p.leadingCoeff * normalize p := by
  have hp' : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rw [normalize_eq_invLeadingCoeff_mul hp]
  calc
    p = p * 1 := (mul_one p).symm
    _ = C p.leadingCoeff * (p * C p.leadingCoeff⁻¹) := by
      rw [← mul_assoc, mul_comm (C p.leadingCoeff) p, mul_assoc, ← map_mul,
        mul_inv_cancel₀ hp', map_one]

/-- The sign correction for one normalized transition is a scalar computed
from two adjacent monic rows. -/
theorem sturmStep_leadingCoeff_normalize {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ((-p) % q).leadingCoeff =
      p.leadingCoeff * ((-normalize p) % normalize q).leadingCoeff := by
  have hnorm := normalize_eq_invLeadingCoeff_mul hq
  have hEq : (-p) % q = C p.leadingCoeff * ((-normalize p) % normalize q) := by
    rw [Polynomial.mod_def, ← hnorm]
    have ha : -p = p.leadingCoeff • (-normalize p) := by
      rw [smul_eq_C_mul, mul_neg]
      exact congrArg Neg.neg (polynomial_eq_leadingCoeff_mul_normalize hp)
    rw [ha, smul_modByMonic, smul_eq_C_mul, Polynomial.mod_def, (monic_normalize hq).leadingCoeff,
      inv_one, map_one, mul_one]
  rw [hEq, leadingCoeff_mul, leadingCoeff_C]

/-- The original sign factors for a triple are obtained from the normalized
preceding rows and the leading coefficient two positions earlier. -/
theorem sturmTriple_leadingCoeff_normalize {p q a b c : K[X]} {pre suffix : List K[X]}
    (h : sturmSeq p q = pre ++ (a :: b :: c :: suffix)) :
    c.leadingCoeff = a.leadingCoeff * ((-normalize a) % normalize b).leadingCoeff := by
  have ha : a ∈ sturmSeq p q := by simp [h]
  have hb : b ∈ sturmSeq p q := by simp [h]
  rw [sturmSeq_triple_eq_remainder pre suffix a b c h]
  exact sturmStep_leadingCoeff_normalize (ne_zero_of_mem_sturmSeq ha) (ne_zero_of_mem_sturmSeq hb)

omit [DecidableEq K] in
/-- The two parities can accumulate their independent sign corrections in parallel. -/
theorem twoStepMultipliers_product (values ratios : ℕ → K) (parity count : ℕ)
    (hstep : ∀ i, i + 2 ≤ parity + 2 * count → values (i + 2) = values i * ratios i) :
    values (parity + 2 * count) =
      values parity * ∏ i ∈ Finset.range count, ratios (parity + 2 * i) := by
  induction count with
  | zero => simp
  | succ count ih =>
    have hmore := hstep (parity + 2 * count) (by omega)
    have hprev := ih fun i hi => hstep i (by omega)
    rw [Nat.mul_succ, ← Nat.add_assoc, hmore, hprev, Finset.prod_range_succ, mul_assoc]

end PolynomialSystems
