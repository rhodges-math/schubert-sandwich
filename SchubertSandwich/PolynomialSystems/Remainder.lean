import SchubertSandwich.PolynomialSystems.Coefficients
import SchubertSandwich.PolynomialSystems.BoundedSupport
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Removing excess monomial coefficients

Inverting the excess relation matrix removes all excess coefficients from a truncated
polynomial. The resulting polynomial has the same class in the perturbed quotient.
-/

namespace PolynomialSystems

open Matrix

variable {K σ : Type*} [Field K] [Finite σ] [DecidableEq σ]

/-- Coefficients solving the excess relation system for a polynomial. -/
noncomputable def excessCoefficients (f : σ → MvPolynomial σ K) (D : σ → ℕ) (m : ℕ) (ε : K)
    (p : MvPolynomial σ K) : ExcessExponent σ D m → K :=
  (Matrix.scalar (ExcessExponent σ D m) ε + relationMatrix f D m)⁻¹ *ᵥ
    (fun exponent => p.coeff exponent.1.1)

/-- The inverse coefficient vector solves the excess relation system. -/
theorem excessCoefficients_solve (f : σ → MvPolynomial σ K) (D : σ → ℕ) (m : ℕ) (ε : K)
    (p : MvPolynomial σ K)
    (hdet : (Matrix.scalar (ExcessExponent σ D m) ε + relationMatrix f D m).det ≠ 0) :
    (Matrix.scalar (ExcessExponent σ D m) ε + relationMatrix f D m) *ᵥ
        excessCoefficients f D m ε p = (fun exponent => p.coeff exponent.1.1) := by
  unfold excessCoefficients
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

/-- Subtract the relation combination that removes the excess coefficients. -/
noncomputable def excessRemainder (f : σ → MvPolynomial σ K) (D : σ → ℕ) (m : ℕ) (ε : K)
    (p : MvPolynomial σ K) : MvPolynomial σ K :=
  p - ∑ exponent : ExcessExponent σ D m,
    excessCoefficients f D m ε p exponent • perturbationRelation f D ε exponent

/-- A polynomial and its relation remainder belong to the same truncation. -/
theorem excessRemainder_mem_truncation {f : σ → MvPolynomial σ K} {D : σ → ℕ} {m : ℕ}
    (hdegree : ∀ i, (f i).totalDegree ≤ D i) (ε : K) {p : MvPolynomial σ K}
    (hp : p ∈ MvPolynomial.restrictTotalDegree σ K m) :
    excessRemainder f D m ε p ∈ MvPolynomial.restrictTotalDegree σ K m := by
  apply (MvPolynomial.restrictTotalDegree σ K m).sub_mem hp
  apply Submodule.sum_mem
  intro exponent _
  apply Submodule.smul_mem
  exact (MvPolynomial.mem_restrictTotalDegree σ m _).mpr
    (totalDegree_perturbationRelation hdegree ε exponent)

/-- The relation remainder has zero coefficient at every excess exponent. -/
theorem excessRemainder_coeff (f : σ → MvPolynomial σ K) (D : σ → ℕ) (m : ℕ) (ε : K)
    (p : MvPolynomial σ K)
    (hdet : (Matrix.scalar (ExcessExponent σ D m) ε + relationMatrix f D m).det ≠ 0)
    (row : ExcessExponent σ D m) : (excessRemainder f D m ε p).coeff row.1.1 = 0 := by
  have hcoefficient (column : ExcessExponent σ D m) :
      (perturbationRelation f D ε column).coeff row.1.1 =
        (Matrix.scalar (ExcessExponent σ D m) ε + relationMatrix f D m) row column :=
    congrArg (fun A => A row column) (relation_coefficients_eq f D m ε)
  have hsolve := congrFun (excessCoefficients_solve f D m ε p hdet) row
  change (∑ column, (Matrix.scalar (ExcessExponent σ D m) ε +
      relationMatrix f D m) row column * excessCoefficients f D m ε p column) =
    p.coeff row.1.1 at hsolve
  have hsum :
      (∑ column : ExcessExponent σ D m,
        excessCoefficients f D m ε p column *
          (perturbationRelation f D ε column).coeff row.1.1) = p.coeff row.1.1 := by
    convert hsolve using 1
    apply Finset.sum_congr rfl
    intro column _
    rw [hcoefficient, mul_comm]
  change (MvPolynomial.coeffAddMonoidHom (R := K) row.1.1)
    (p - ∑ exponent : ExcessExponent σ D m,
      excessCoefficients f D m ε p exponent • perturbationRelation f D ε exponent) = 0
  rw [map_sub]
  simp only [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul, smul_eq_mul, hsum, sub_self]

/-- Removing excess coefficients preserves the polynomial class modulo the perturbed ideal. -/
theorem excessRemainder_quotient (f : σ → MvPolynomial σ K) (D : σ → ℕ) (m : ℕ) (ε : K)
    (p : MvPolynomial σ K) :
    (Ideal.Quotient.mkₐ K (perturbationIdeal f D ε)) (excessRemainder f D m ε p) =
      (Ideal.Quotient.mkₐ K (perturbationIdeal f D ε)) p := by
  let projection := Ideal.Quotient.mkₐ K (perturbationIdeal f D ε)
  have hrelation (exponent : ExcessExponent σ D m) :
      projection (perturbationRelation f D ε exponent) = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (perturbationRelation_mem_span f D ε exponent)
  change projection (excessRemainder f D m ε p) = projection p
  simp only [excessRemainder, map_sub, map_sum, map_smul, hrelation, smul_zero,
    Finset.sum_const_zero, sub_zero]

end PolynomialSystems
