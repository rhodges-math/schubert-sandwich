import SchubertSandwich.CompactIncidence.PolynomialComponents
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Complex polynomial matrix numerators on real coordinates -/

noncomputable section

namespace Sandwich

open MvPolynomial
open scoped BigOperators

variable {d n : ℕ}

/-- The denominator product on a chosen set of coordinates. -/
def slabDenominatorValue (s : Finset (Fin d)) (x : Fin d → ℝ) : ℝ :=
  ∏ j ∈ s, (1 + x j ^ 2)

/-- The complex-coefficient polynomial for a subproduct of the common denominator. -/
def slabDenominatorFactors (s : Finset (Fin d)) : MvPolynomial (Fin d) ℂ :=
  ∏ j ∈ s, (1 + X j ^ 2)

/-- At real arguments the polynomial evaluates to its real denominator product. -/
theorem slabDenominatorFactors_eval (s : Finset (Fin d)) (x : Fin d → ℝ) :
    eval (Complex.ofReal ∘ x) (slabDenominatorFactors s) = (slabDenominatorValue s x : ℂ) := by
  change eval (Complex.ofReal ∘ x) (slabDenominatorFactors s) =
    Complex.ofRealHom (slabDenominatorValue s x)
  simp only [slabDenominatorFactors, slabDenominatorValue, map_prod, map_add, map_one, map_pow,
    eval_X, Function.comp_apply]
  rfl

/-- Each selected coordinate contributes a quadratic factor. -/
theorem slabDenominatorFactors_degree (s : Finset (Fin d)) :
    (slabDenominatorFactors s).totalDegree ≤ 2 * s.card := by
  unfold slabDenominatorFactors
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _ ∈ s, 2 := Finset.sum_le_sum fun j _ =>
      (totalDegree_add _ _).trans (max_le (by simp)
        ((totalDegree_pow (X j : MvPolynomial (Fin d) ℂ) 2).trans (by simp)))
    _ = 2 * s.card := by simp [Nat.mul_comm]

/-- Disjoint coordinate products multiply without repeating a factor. -/
theorem slabDenominatorValue_union {s t : Finset (Fin d)} (h : Disjoint s t) (x : Fin d → ℝ) :
    slabDenominatorValue (s ∪ t) x = slabDenominatorValue s x * slabDenominatorValue t x :=
  Finset.prod_union h

/-- Clearing one denominator factor for each coordinate in the index set gives
a polynomial matrix of degree bounded by twice the index set size. -/
structure BoxMatrixNumerator (s : Finset (Fin d))
    (M : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) where
  /-- The matrix of complex numerator polynomials. -/
  entries : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) ℂ)
  /-- Every entry has a degree bound accounting for its denominator factors. -/
  degree_le : ∀ i j, (entries i j).totalDegree ≤ 2 * s.card
  /-- Evaluation of the numerator is the real denominator times the matrix. -/
  eval_entries : ∀ x, entries.map (MvPolynomial.eval (Complex.ofReal ∘ x)) =
    slabDenominatorValue s x • M x

namespace BoxMatrixNumerator

variable {s t : Finset (Fin d)} {M N : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}

/-- A constant matrix has constant numerator and uses no coordinate. -/
def constant (M : Matrix (Fin n) (Fin n) ℂ) :
    BoxMatrixNumerator (∅ : Finset (Fin d)) (fun _ => M) where
  entries := fun i j => C (M i j)
  degree_le i j := by simp
  eval_entries x := by
    apply Matrix.ext
    intro i j
    change eval (Complex.ofReal ∘ x) (C (M i j)) = (slabDenominatorValue ∅ x • M) i j
    simp [slabDenominatorValue]

/-- The identity factor introduces no coordinate. -/
def one : BoxMatrixNumerator (∅ : Finset (Fin d)) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) :=
  constant 1

/-- Multiply two numerator matrices when their denominator factors are disjoint. -/
def mul (A : BoxMatrixNumerator s M) (B : BoxMatrixNumerator t N) (hst : Disjoint s t) :
    BoxMatrixNumerator (s ∪ t) (fun x => M x * N x) where
  entries := A.entries * B.entries
  degree_le i j := by
    rw [Matrix.mul_apply, Finset.card_union_of_disjoint hst, Nat.mul_add]
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (A.degree_le i k) (B.degree_le k j))
  eval_entries x := by
    calc
      (A.entries * B.entries).map (MvPolynomial.eval (Complex.ofReal ∘ x)) =
          A.entries.map (MvPolynomial.eval (Complex.ofReal ∘ x)) *
            B.entries.map (MvPolynomial.eval (Complex.ofReal ∘ x)) := Matrix.map_mul
      _ = _ := by rw [A.eval_entries, B.eval_entries, slabDenominatorValue_union hst,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem eval_conjugate_on_real (p : MvPolynomial (Fin d) ℂ) (x : Fin d → ℝ) :
    eval (Complex.ofReal ∘ x) (map (starRingEnd ℂ) p) =
      star (eval (Complex.ofReal ∘ x) p) := by
  rw [eval_map]
  change _ = starRingEnd ℂ (eval (Complex.ofReal ∘ x) p)
  rw [eval₂_comp]
  congr 1
  funext j
  simp [Function.comp_apply]

/-- Conjugate transpose transposes the entries and conjugates their coefficients. -/
def adjoint (A : BoxMatrixNumerator s M) :
    BoxMatrixNumerator s (fun x => (M x).conjTranspose) where
  entries := fun i j => map (starRingEnd ℂ) (A.entries j i)
  degree_le i j :=
    (Finset.sup_mono (support_map_subset (starRingEnd ℂ) (A.entries j i))).trans
      (A.degree_le j i)
  eval_entries x := by
    calc
      _ = (A.entries.map (MvPolynomial.eval (Complex.ofReal ∘ x))).conjTranspose := by
        apply Matrix.ext
        intro i j
        change eval (Complex.ofReal ∘ x) (map (starRingEnd ℂ) (A.entries j i)) =
          star (eval (Complex.ofReal ∘ x) (A.entries j i))
        exact eval_conjugate_on_real _ _
      _ = _ := by rw [A.eval_entries, Matrix.conjTranspose_smul, star_trivial]

/-- Add any missing denominator factors without affecting the represented matrix. -/
def extend (A : BoxMatrixNumerator s M) (hst : s ⊆ t) : BoxMatrixNumerator t M where
  entries := fun i j => slabDenominatorFactors (t \ s) * A.entries i j
  degree_le i j := by
    have hc : (t \ s).card + s.card = t.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hst]
    refine (totalDegree_mul _ _).trans ((Nat.add_le_add
      (slabDenominatorFactors_degree (t \ s)) (A.degree_le i j)).trans ?_)
    rw [← Nat.mul_add, hc]
  eval_entries x := by
    ext i j
    have hv := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B i j) (A.eval_entries x)
    have hQ : slabDenominatorValue (t \ s) x * slabDenominatorValue s x =
        slabDenominatorValue t x := by
      rw [← slabDenominatorValue_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hst]
    simp only [Matrix.map_apply, Matrix.smul_apply, Complex.real_smul] at hv
    change eval (Complex.ofReal ∘ x) (slabDenominatorFactors (t \ s) * A.entries i j) =
      (slabDenominatorValue t x : ℂ) * M x i j
    rw [map_mul, slabDenominatorFactors_eval, hv, ← mul_assoc, ← Complex.ofReal_mul, hQ]

end BoxMatrixNumerator

end Sandwich
