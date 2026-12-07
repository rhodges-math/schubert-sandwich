import SchubertSandwich.PolynomialSystems.Roadmaps.ParametricPowerElimination
import SchubertSandwich.PolynomialSystems.Roadmaps.ParametricSeparability
import SchubertSandwich.PolynomialSystems.Roadmaps.DualPolynomialEvaluation

/-! # Polar simplicity from a separating specialization -/

namespace PolynomialSystems

open Finset Matrix MvPolynomial TrivSqZeroExt
open scoped Classical

universe u

variable {K A B : Type u} {σ : Type*} [Field K] [Field A] [Field B] [Fintype σ]

private theorem evalDirectional_zero_of_regularMatrix {D : σ → ℕ} (hD : ∀ i, 0 < D i)
    (M : Matrix ((i : σ) → Fin (D i)) ((i : σ) → Fin (D i)) (Polynomial K))
    (f : Polynomial K →+* B) (x v : σ → B) (value : MvPolynomial σ (Polynomial K))
    (hsep : (M.map f).charpoly.Separable)
    (hdual : (M.map ((inlHom B B).comp f)) *ᵥ powerEvaluationVector (D := D) (dualPoint x v) =
      fun j => eval₂Hom ((inlHom B B).comp f) (dualPoint x v) value *
        powerEvaluationVector (D := D) (dualPoint x v) j) :
    evalDirectional f x v value = 0 := by
  classical
  let g := inlHom B B
  let α := eval₂Hom f x value
  let β := evalDirectional f x v value
  let q := (M.map f).charpoly
  have hroot := charpoly_eval_eq_zero_of_mulVec_eq (M.map (g.comp f)) _ _
    (powerEvaluationVector_constant hD (dualPoint x v))
    (eval₂Hom (g.comp f) (dualPoint x v) value) hdual
  rw [Matrix.charpoly_map, ← Polynomial.map_map, ← Matrix.charpoly_map,
    ← Polynomial.eval₂_eq_eval_map, eval₂Hom_dualPoint, polynomial_eval₂_dual] at hroot
  have hα : q.IsRoot α := congrArg TrivSqZeroExt.fst hroot
  have hβ : q.derivative.eval α * β = 0 := congrArg TrivSqZeroExt.snd hroot
  apply (mul_eq_zero.mp hβ).resolve_left
  intro hc
  obtain ⟨a, b, hbez⟩ := hsep
  change a * q + b * q.derivative = 1 at hbez
  have hzero := congrArg (Polynomial.evalRingHom α) hbez
  change q.eval α = 0 at hα
  simp only [map_add, map_mul, map_one, Polynomial.coe_evalRingHom, hα, hc, mul_zero,
    zero_add, zero_ne_one] at hzero

end PolynomialSystems
