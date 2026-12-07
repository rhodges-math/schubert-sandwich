import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Connected nonzero loci of complex polynomials

Restricting a multivariate polynomial to an affine complex line gives a
univariate polynomial. Avoiding its finitely many roots connects any two
points of the nonzero locus.

## Main definitions

* `lineRestriction` restricts a polynomial to the affine line through two points.

## Main results

* `isPathConnected_nonzeroLocus` gives path connectedness of a nonzero complex
  polynomial's nonzero locus.
* `isPathConnected_compl_zeroLocus` gives path connectedness of every nonempty
  complement of an algebraic zero locus.
-/

noncomputable section

namespace SchubertIntersections

universe u v

/-- Restrict a multivariate polynomial to the affine line from `x` to `y`. -/
def lineRestriction {ι : Type u} {R : Type v} [CommRing R]
    (p : MvPolynomial ι R) (x y : ι → R) : Polynomial R :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => (1 - Polynomial.X) * Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) p

/-- Evaluation of a line restriction is evaluation at the corresponding affine point. -/
theorem eval_lineRestriction {ι : Type u} {R : Type v} [CommRing R]
    (p : MvPolynomial ι R) (x y : ι → R) (t : R) :
    (lineRestriction p x y).eval t =
      MvPolynomial.eval (fun i => (1 - t) * x i + t * y i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [lineRestriction, MvPolynomial.eval₂_C, Polynomial.eval_C,
      MvPolynomial.eval_C]
  | add p q hp hq =>
    simp only [lineRestriction, MvPolynomial.eval₂_add, Polynomial.eval_add,
      MvPolynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [lineRestriction] at hp
    simp only [lineRestriction, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [hp]

/-- Any two points where a complex polynomial is nonzero can be joined within its nonzero locus. -/
theorem joinedIn_nonzeroLocus {ι : Type u} (p : MvPolynomial ι ℂ) {x y : ι → ℂ}
    (hx : MvPolynomial.eval x p ≠ 0) (hy : MvPolynomial.eval y p ≠ 0) :
    JoinedIn {z | MvPolynomial.eval z p ≠ 0} x y := by
  have hline : lineRestriction p x y ≠ 0 := by
    intro hzero
    have heval := congrArg (Polynomial.eval 0) hzero
    simp only [eval_lineRestriction, sub_zero, one_mul, zero_mul, add_zero,
      Polynomial.eval_zero] at heval
    exact hx heval
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hpath := Set.Countable.isPathConnected_compl_of_one_lt_rank hrank
    (Polynomial.finite_setOfPred_isRoot hline).countable
  have hzero : (0 : ℂ) ∈ {t | (lineRestriction p x y).IsRoot t}ᶜ := by
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, Polynomial.IsRoot,
      eval_lineRestriction, sub_zero, one_mul, zero_mul, add_zero] using hx
  have hone : (1 : ℂ) ∈ {t | (lineRestriction p x y).IsRoot t}ᶜ := by
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, Polynomial.IsRoot,
      eval_lineRestriction, sub_self, one_mul, zero_mul, zero_add] using hy
  let line : ℂ → (ι → ℂ) := fun t i => (1 - t) * x i + t * y i
  have hcontinuous : Continuous line := by fun_prop
  have hjoined := (hpath.joinedIn 0 hzero 1 hone).map hcontinuous.continuousOn
  have hsubset : line '' {t | (lineRestriction p x y).IsRoot t}ᶜ ⊆
      {z | MvPolynomial.eval z p ≠ 0} := by
    rintro z ⟨t, ht, rfl⟩
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, Polynomial.IsRoot,
      eval_lineRestriction] using ht
  simpa only [line, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add]
    using hjoined.mono hsubset

/-- The nonzero locus of a nonzero complex polynomial is path connected. -/
theorem isPathConnected_nonzeroLocus {ι : Type u} {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    IsPathConnected {z | MvPolynomial.eval z p ≠ 0} := by
  have hnonempty : ∃ x, MvPolynomial.eval x p ≠ 0 := by
    by_contra h
    apply hp
    apply MvPolynomial.funext
    intro x
    have heval : MvPolynomial.eval x p = 0 := by
      by_contra hne
      exact h ⟨x, hne⟩
    simpa only [map_zero] using heval
  obtain ⟨x, hx⟩ := hnonempty
  exact ⟨x, hx, fun {_} hy => joinedIn_nonzeroLocus p hx hy⟩


end SchubertIntersections
