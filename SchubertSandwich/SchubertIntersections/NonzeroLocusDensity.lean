import SchubertSandwich.SchubertIntersections.NonzeroLocus
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Density of polynomial nonvanishing over the complex numbers -/

namespace SchubertIntersections

/-- Every point is in the closure of the nonzero locus of a nonzero complex polynomial. -/
theorem dense_nonzeroLocus {ι : Type*} {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    Dense {x | MvPolynomial.eval x p ≠ 0} := by
  obtain ⟨y, hy⟩ := (isPathConnected_nonzeroLocus hp).nonempty
  intro x
  let restriction := lineRestriction p x y
  have hrestriction : restriction ≠ 0 := by
    intro h
    have hvalue := congrArg (Polynomial.eval 1) h
    simp only [restriction, eval_lineRestriction, sub_self, zero_mul, one_mul, zero_add,
      Polynomial.eval_zero] at hvalue
    exact hy hvalue
  let A := {t | restriction.IsRoot t}ᶜ
  have hdense : Dense A := (Polynomial.finite_setOfPred_isRoot hrestriction).countable.dense_compl ℂ
  let line : ℂ → ι → ℂ := fun t i => (1 - t) * x i + t * y i
  have hcontinuous : Continuous line := by fun_prop
  have h0 : line 0 = x := by simp only [line, sub_zero, one_mul, zero_mul, add_zero]
  have hmem : line 0 ∈ closure (line '' A) :=
    mem_closure_image (hcontinuous.continuousAt : ContinuousAt line 0) (hdense 0)
  have hsubset : line '' A ⊆ {value | MvPolynomial.eval value p ≠ 0} := by
    rintro value ⟨t, ht, rfl⟩
    simpa only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, Polynomial.IsRoot, restriction,
      eval_lineRestriction, line] using ht
  exact closure_mono hsubset (h0 ▸ hmem)

end SchubertIntersections
