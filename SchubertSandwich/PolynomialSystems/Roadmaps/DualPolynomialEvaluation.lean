import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative

/-! # The first derivative as the infinitesimal coefficient of evaluation -/

namespace PolynomialSystems

open MvPolynomial TrivSqZeroExt

variable {R A σ : Type*} [CommRing R] [CommRing A] [Fintype σ]

/-- Evaluation of a directional derivative with coefficient promotion. -/
noncomputable def evalDirectional (f : R →+* A) (x v : σ → A) (p : MvPolynomial σ R) : A :=
  ∑ i, v i * eval₂Hom f x (pderiv i p)

/-- A dual number with prescribed constant and first-order coefficients. -/
def dualPair (a b : A) : DualNumber A := ⟨a, b⟩

/-- A coordinate vector together with its first-order displacement. -/
def dualPoint (x v : σ → A) : σ → DualNumber A :=
  fun i => dualPair (x i) (v i)

/-- Evaluation on dual coordinates gives the value and the directional derivative. -/
theorem eval₂Hom_dualPoint (f : R →+* A) (x v : σ → A) (p : MvPolynomial σ R) :
    eval₂Hom ((inlHom A A).comp f) (dualPoint x v) p =
      dualPair (eval₂Hom f x p) (evalDirectional f x v p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    apply TrivSqZeroExt.ext
    · simp [eval₂Hom_C, inlHom, dualPair]
    · simp [eval₂Hom_C, inlHom, dualPair, evalDirectional]
  | add p q hp hq =>
    rw [map_add, hp, hq]
    apply TrivSqZeroExt.ext
    · change eval₂Hom f x p + eval₂Hom f x q = eval₂Hom f x (p + q)
      exact (map_add _ _ _).symm
    · change evalDirectional f x v p + evalDirectional f x v q = evalDirectional f x v (p + q)
      simp only [evalDirectional, map_add, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    let F := eval₂Hom f x
    have hfirst :
        (∑ i, v i * (F (pderiv i p) * x j)) = (∑ i, v i * F (pderiv i p)) * x j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hsecond :
        (∑ i, v i * (F p * F (pderiv i (X j)))) = v j * F p := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [pderiv_X_of_ne hi.symm]
      · simp
    rw [map_mul, hp, eval₂Hom_X']
    apply TrivSqZeroExt.ext
    · change F p * x j = F (p * X j)
      rw [map_mul, eval₂Hom_X']
    · change F p * v j + evalDirectional f x v p * x j = evalDirectional f x v (p * X j)
      simp only [evalDirectional, pderiv_mul, map_add, map_mul, eval₂Hom_X', mul_add,
        Finset.sum_add_distrib]
      change _ = (∑ i, v i * (F (pderiv i p) * x j)) + (∑ i, v i * (F p * F (pderiv i (X j))))
      rw [hfirst, hsecond]
      ring

omit [CommRing R] [Fintype σ] in
/-- The scalar coefficient of a dual root is an ordinary root.
Its first-order coefficient is multiplied by the derivative there. -/
theorem polynomial_eval₂_dual {p : Polynomial A} (x v : A) :
    p.eval₂ (inlHom A A) (dualPair x v) =
      dualPair (p.eval x) (p.derivative.eval x * v) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.eval₂_C]
    apply TrivSqZeroExt.ext <;> simp [inlHom, dualPair]
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, hp, hq]
    apply TrivSqZeroExt.ext
    · change p.eval x + q.eval x = (p + q).eval x
      rw [Polynomial.eval_add]
    · change p.derivative.eval x * v + q.derivative.eval x * v = (p + q).derivative.eval x * v
      rw [Polynomial.derivative_add, Polynomial.eval_add, add_mul]
  | monomial n a ih =>
    have he : Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by rw [pow_succ, mul_assoc]
    rw [he, Polynomial.eval₂_mul, ih, Polynomial.eval₂_X]
    apply TrivSqZeroExt.ext
    · change (Polynomial.C a * Polynomial.X ^ n).eval x * x =
        ((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X).eval x
      rw [Polynomial.eval_mul_X]
    · rw [DualNumber.snd_mul]
      let q := Polynomial.C a * Polynomial.X ^ n
      change q.eval x * v + (q.derivative.eval x * v) * x = (q * Polynomial.X).derivative.eval x * v
      have hder : (q * Polynomial.X).derivative.eval x = q.derivative.eval x * x + q.eval x := by
        calc
          _ = (q.derivative * Polynomial.X + q * Polynomial.derivative Polynomial.X).eval x :=
            congrArg (Polynomial.eval x) Polynomial.derivative_mul
          _ = _ := by rw [Polynomial.derivative_X, mul_one, Polynomial.eval_add,
            Polynomial.eval_mul_X]
      rw [hder]
      ring

end PolynomialSystems
