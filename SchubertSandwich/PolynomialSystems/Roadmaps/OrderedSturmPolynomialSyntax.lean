import SchubertSandwich.PolynomialSystems.Roadmaps.OrderedSturmArithmeticPrograms
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Polynomial coefficients as field programs -/
namespace PolynomialSystems

open Polynomial

namespace OrderedFieldExpr

variable {n : ℕ}

private def sumList : List (OrderedFieldExpr n) → OrderedFieldExpr n
  | [] => .constant 0
  | e :: rest => .add e (sumList rest)

private theorem eval_sumList {K : Type*} [Field K] [LinearOrder K]
    (x : Fin n → K) (es : List (OrderedFieldExpr n)) :
    (sumList es).eval x = (es.map (eval x)).sum := by
  induction es with
  | nil => simp [sumList, eval]
  | cons e rest ih => rw [sumList, eval, ih, List.map_cons, List.sum_cons]

private def monomialExpr (a : ℤ) (powers : Fin n →₀ ℕ) : OrderedFieldExpr n :=
  .mul (.constant a) (prodFin (fun i => (.coordinate i : OrderedFieldExpr n).pow (powers i)))

/-- Write a multivariate integer polynomial as a finite field expression. -/
noncomputable def ofMvPolynomial (p : MvPolynomial (Fin n) ℤ) : OrderedFieldExpr n :=
  sumList (p.support.toList.map fun e => monomialExpr (p.coeff e) e)

/-- Evaluating the coefficient expression agrees with polynomial evaluation. -/
@[simp] theorem eval_ofMvPolynomial {K : Type*} [Field K] [LinearOrder K]
    (p : MvPolynomial (Fin n) ℤ) (x : Fin n → K) :
    (ofMvPolynomial p).eval x = MvPolynomial.eval₂ (Int.castRingHom K) x p := by
  unfold ofMvPolynomial
  rw [eval_sumList, List.map_map, Finset.sum_map_toList]
  conv_rhs => rw [p.as_sum]
  simp only [MvPolynomial.eval₂_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Function.comp_apply, monomialExpr, eval, eval_prodFin, eval_pow,
    MvPolynomial.eval₂_monomial]
  congr 1
  exact (Finsupp.prod_fintype e (fun i m => x i ^ m) (fun _ => pow_zero _)).symm

end OrderedFieldExpr

namespace CoefficientProgram

variable {n D : ℕ}

/-- Split the first variable out as the univariate indeterminate. -/
noncomputable def splitFirstVariable (p : MvPolynomial (Fin (n + 1)) ℤ) : CoefficientProgram n D :=
  fun i => OrderedFieldExpr.ofMvPolynomial ((MvPolynomial.finSuccEquiv ℤ n p).coeff i.val)

/-- Splitting off the first variable commutes with specializing all other variables. -/
theorem eval_splitFirst {K : Type*} [Field K]
    (p : MvPolynomial (Fin (n + 1)) ℤ) (x : Fin n → K) (t : K) :
    (Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom K) x)
      (MvPolynomial.finSuccEquiv ℤ n p)).eval t =
      MvPolynomial.eval₂ (Int.castRingHom K) (Fin.cons t x) p := by
  rw [Polynomial.eval_map]
  let f := (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (Int.castRingHom K) x) t).comp
    (MvPolynomial.finSuccEquiv ℤ n).toRingHom
  let g := MvPolynomial.eval₂Hom (Int.castRingHom K) (Fin.cons t x)
  change f p = g p
  suffices h : f = g by rw [h]
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [f, g]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [f, g, MvPolynomial.finSuccEquiv_X_zero]
    · simp [f, g, MvPolynomial.finSuccEquiv_X_succ]

/-- The univariate coefficient program evaluates the multivariate polynomial
with the first coordinate free. -/
theorem splitFirstVariable_eval {K : Type*} [Field K] [LinearOrder K]
    (p : MvPolynomial (Fin (n + 1)) ℤ)
    (hp : (MvPolynomial.finSuccEquiv ℤ n p).natDegree ≤ D) (x : Fin n → K) (t : K) :
    ((splitFirstVariable (D := D) p).polynomial x).eval t =
      MvPolynomial.eval₂ (Int.castRingHom K) (Fin.cons t x) p := by
  let q := Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom K) x)
    (MvPolynomial.finSuccEquiv ℤ n p)
  have hq : q.natDegree ≤ D := natDegree_map_le.trans hp
  have he : (splitFirstVariable (D := D) p).polynomial x = q := by
    apply polynomial_eq_of_coeff_eq _ _ hq
    intro i
    simp [splitFirstVariable, q]
  rw [he]
  exact eval_splitFirst p x t

end CoefficientProgram

end PolynomialSystems
