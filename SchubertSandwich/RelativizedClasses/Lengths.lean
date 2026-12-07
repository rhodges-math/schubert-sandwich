import Complexitylib.Classes.P
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Fixed polynomial lengths

Natural polynomials evaluated on polynomial-time unary numbers are polynomial-time in unary.
Conversely, every unary polynomial-time length has one fixed polynomial bound in input length.
-/

namespace RelativizedClasses

open Complexity

/-- Evaluating a fixed natural polynomial preserves unary polynomial-time computability. -/
theorem polynomial_eval_unary (p : Polynomial ℕ) {f : List Bool → ℕ} (hf : UnaryFn f) :
    UnaryFn fun x => p.eval (f x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial degree coefficient =>
      simpa only [Polynomial.eval_monomial] using
        (UnaryFn.const coefficient).mul (hf.pow_const degree)

/-- A fixed polynomial in the input length is a unary polynomial-time query or witness budget. -/
theorem polynomialLength_unary (p : Polynomial ℕ) :
    UnaryFn fun x : List Bool => p.eval x.length :=
  polynomial_eval_unary p (UnaryFn.length id_mem_FP)

/-- Every unary polynomial-time length is bounded by a fixed natural polynomial. -/
theorem unaryFn_polynomial_bound {f : List Bool → ℕ} (hf : UnaryFn f) :
    ∃ p : Polynomial ℕ, ∀ x, f x ≤ p.eval x.length := by
  obtain ⟨p, hp⟩ := Cobham.output_length_poly_of_mem_FP hf
  exact ⟨p, fun x => by simpa only [List.length_replicate] using hp x⟩

end RelativizedClasses
