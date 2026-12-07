
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.DegreeMask
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.QuotientMatrix
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.LinearCombination

/-! # Recovering the roots of the linear quotients in a signed remainder sequence -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

private theorem normalize_quotient_eq_scale (p q : K[X]) (hq : q ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ normalize p / normalize q = C c * (p / q) := by
  let a : K := ↑(normUnit p.leadingCoeff)
  let b : K := ↑(normUnit q.leadingCoeff)
  have ha : a ≠ 0 := Units.ne_zero _
  have hb : b ≠ 0 := Units.ne_zero _
  have hp' : normalize p = C a * p := by rw [normalize_apply, coe_normUnit, mul_comm]
  have hq' : normalize q = C b * q := by rw [normalize_apply, coe_normUnit, mul_comm]
  let c := a / b
  refine ⟨c, div_ne_zero ha hb, ?_⟩
  have hmonic := monic_normalize hq
  rw [← divByMonic_eq_div _ hmonic]
  apply (div_modByMonic_unique (C c * (p / q)) (C a * (p % q)) hmonic ?_).1
  constructor
  · rw [hp', hq']
    have hbc : b * c = a := by dsimp [c]; field_simp [hb]
    have hscale : (C b * q) * (C c * (p / q)) = C a * (q * (p / q)) := by
      calc
        _ = (C b * C c) * (q * (p / q)) := by ring
        _ = _ := by rw [← C_mul, hbc]
    rw [hscale, ← mul_add, add_comm (p % q), EuclideanDomain.div_add_mod]
  · rw [degree_C_mul_of_isUnit (Ne.isUnit ha), degree_normalize]
    exact degree_mod_lt _ hq

omit [DecidableEq K] in
private theorem linearPolynomial_root_eq {f : K[X]} (hf : f.natDegree = 1) (x : K) :
    f.IsRoot x ↔ x = -f.coeff 0 / f.coeff 1 := by
  have hne : f.coeff 1 ≠ 0 := by
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hf
    rw [← hf, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf0
  have hdegree : f.degree ≤ 1 := degree_le_of_natDegree_le (hf.le)
  rw [Polynomial.IsRoot]
  conv_lhs => rw [eq_X_add_C_of_degree_le_one hdegree]
  simp only [eval_add, eval_mul, eval_X, eval_C]
  rw [eq_div_iff hne]
  constructor <;> intro h <;> linear_combination h

/-- The quotient root from the two Cramer numerators, when the degree drop is one. -/
noncomputable def determinantLinearQuotientRoot (p q : K[X]) : Option K :=
  if h : p.natDegree = q.natDegree + 1 then
    let W := polynomialQuotientWidth p q
    let hW : W = 2 := by simp [W, polynomialQuotientWidth, h]
    let M := polynomialQuotientMatrix q W
    let v := M.cramer (fun i => p.coeff (q.natDegree + i.val))
    some (-v ⟨0, by omega⟩ / v ⟨1, by omega⟩)
  else none

omit [DecidableEq K] in
/-- The common determinant denominator cancels when forming the root of the linear quotient. -/
theorem determinantLinearQuotientRoot_eq {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p.natDegree = q.natDegree + 1) :
    determinantLinearQuotientRoot p q =
      some (-(p / q).coeff 0 / (p / q).coeff 1) := by
  let W := polynomialQuotientWidth p q
  have hW : W = 2 := by simp [W, polynomialQuotientWidth, h]
  let M := polynomialQuotientMatrix q W
  let v := M.cramer (fun i => p.coeff (q.natDegree + i.val))
  have hdeg : q.natDegree ≤ p.natDegree := by omega
  have hs := polynomialQuotientMatrix_cramer hp hq hdeg
  change M.det⁻¹ • v = fun i => (p / q).coeff i.val at hs
  have h1 : M.det⁻¹ * v ⟨0, by omega⟩ = (p / q).coeff 0 := congrFun hs ⟨0, by omega⟩
  have h2 : M.det⁻¹ * v ⟨1, by omega⟩ = (p / q).coeff 1 := congrFun hs ⟨1, by omega⟩
  have hdet : M.det ≠ 0 := by
    change (polynomialQuotientMatrix q W).det ≠ 0
    rw [polynomialQuotientMatrix_det]
    exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq)
  unfold determinantLinearQuotientRoot
  rw [dite_eq_left h]
  change some (-v ⟨0, by omega⟩ / v ⟨1, by omega⟩) =
    some (-(p / q).coeff 0 / (p / q).coeff 1)
  rw [← h1, ← h2, ← mul_neg, mul_div_mul_left _ _ (inv_ne_zero hdet)]

/-- Normalizing the two rows preserves their linear quotient's root. -/
theorem linearQuotientRoot_normalize_spec {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p.natDegree = q.natDegree + 1) (x : K) :
    determinantLinearQuotientRoot (normalize p) (normalize q) = some x ↔ (p / q).IsRoot x := by
  have hnorm : (normalize p).natDegree = (normalize q).natDegree + 1 := by
    simpa only [natDegree_normalize] using h
  have hqdeg : q.natDegree ≤ p.natDegree := by omega
  have hdeg : (p / q).natDegree = 1 := by rw [polynomialQuotient_natDegree hp hq hqdeg, h]; omega
  obtain ⟨c, hc, he⟩ := normalize_quotient_eq_scale p q hq
  rw [determinantLinearQuotientRoot_eq (monic_normalize hp).ne_zero (monic_normalize
    hq).ne_zero hnorm,
    he, linearPolynomial_root_eq hdeg, coeff_C_mul, coeff_C_mul,
    ← mul_neg, mul_div_mul_left _ _ hc, Option.some.injEq, eq_comm]

end PolynomialSystems
