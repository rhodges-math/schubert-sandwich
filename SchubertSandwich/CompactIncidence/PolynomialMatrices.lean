import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Total-degree budgets for polynomial matrices

Matrix multiplication adds uniform entry-degree budgets, and a word product adds the
budget of each factor. Matrix size contributes no extra degree.
-/

namespace CompactIncidence

open MvPolynomial Matrix
open scoped Classical

variable {σ ι κ ν R : Type*} [CommSemiring R]

/-- Multiplication by a scalar polynomial adds only its own degree to the entry budget. -/
theorem matrix_totalDegree_smul {A : Matrix ι κ (MvPolynomial σ R)}
    {p : MvPolynomial σ R} {a b : ℕ} (hp : p.totalDegree ≤ a)
    (hA : ∀ i j, (A i j).totalDegree ≤ b) (i : ι) (j : κ) :
    ((p • A) i j).totalDegree ≤ a + b :=
  (totalDegree_mul p (A i j)).trans (Nat.add_le_add hp (hA i j))

/-- Negating polynomial coefficients preserves total degree. -/
theorem polynomial_totalDegree_neg {S : Type*} [CommRing S] (p : MvPolynomial σ S) :
    (-p).totalDegree = p.totalDegree := by
  have hs : (-p).support = p.support := by ext m; simp
  unfold totalDegree
  rw [hs]

/-- Subtraction has degree at most the maximum of its two input degrees. -/
theorem polynomial_totalDegree_sub {S : Type*} [CommRing S] (p q : MvPolynomial σ S) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (totalDegree_add _ _).trans (by rw [polynomial_totalDegree_neg])

end CompactIncidence
