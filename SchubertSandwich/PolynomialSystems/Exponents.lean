import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Exponents in a finite coordinate box

Monomials whose exponents are all below a degree bound are indexed by a finite function
space. Their number and total degrees supply the truncation used for polynomial quotients.
-/

namespace PolynomialSystems

/-- Finitely supported exponents below their separate coordinate bounds. -/
abbrev BoundedExponent {σ : Type*} (D : σ → ℕ) :=
  ↥{exponent : σ →₀ ℕ | ∀ i, exponent i < D i}

/-- The sum of the largest permitted coordinate exponents. -/
def exponentBoxDegree {σ : Type*} [Fintype σ] (D : σ → ℕ) : ℕ := ∑ i, (D i - 1)

/-- Bounded exponents are functions into the corresponding finite intervals. -/
noncomputable def boundedExponentEquiv {σ : Type*} [Finite σ] (D : σ → ℕ) :
    BoundedExponent D ≃ ((i : σ) → Fin (D i)) where
  toFun exponent i := ⟨exponent.1 i, exponent.2 i⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val), fun i => (f i).isLt⟩
  left_inv exponent := Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply exponent.1)
  right_inv f := by
    funext i
    apply Fin.ext
    rfl

/-- Bounded exponents over a finite coordinate set form a finite type. -/
noncomputable instance {σ : Type*} [Fintype σ] [DecidableEq σ] (D : σ → ℕ) :
    Fintype (BoundedExponent D) :=
  Fintype.ofEquiv ((i : σ) → Fin (D i)) (boundedExponentEquiv D).symm

/-- The size of a coordinatewise exponent box is the product of its bounds. -/
theorem card_boundedExponent {σ : Type*} [Fintype σ] [DecidableEq σ] (D : σ → ℕ) :
    Fintype.card (BoundedExponent D) = ∏ i, D i := by
  rw [Fintype.card_congr (boundedExponentEquiv D)]
  simp only [Fintype.card_pi, Fintype.card_fin]

/-- The total degree of a bounded exponent is at most the sum of the separate bounds minus one
in each coordinate. -/
theorem boundedExponent_sum_le {σ : Type*} [Fintype σ] {D : σ → ℕ}
    (exponent : BoundedExponent D) :
    exponent.1.sum (fun _ value => value) ≤ exponentBoxDegree D := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), exponentBoxDegree]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [Nat.pred_eq_sub_one] using Nat.le_pred_of_lt (exponent.2 i)

end PolynomialSystems
