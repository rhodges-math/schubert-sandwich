import SchubertSandwich.PolynomialSystems.QuotientBound
import SchubertSandwich.PolynomialSystems.Evaluation

/-! # Counting the roots of a generic diagonal perturbation

The finite singular-shift set is the only exception to the quotient dimension bound.
Evaluation homomorphisms then bound every common zero, without a simplicity hypothesis.
-/

namespace PolynomialSystems

variable {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

/-- Parameters where the excess relation matrix at the stabilization degree is singular. -/
noncomputable def exceptionalParameters (f : σ → MvPolynomial σ K) (D : σ → ℕ) : Set K :=
  {ε | (Matrix.scalar (ExcessExponent σ D (exponentBoxDegree D + 1)) ε +
    relationMatrix f D (exponentBoxDegree D + 1)).det = 0}

/-- Only finitely many parameters are exceptional for the chosen polynomial system. -/
theorem finite_exceptionalParameters (f : σ → MvPolynomial σ K) (D : σ → ℕ) :
    (exceptionalParameters f D).Finite :=
  finite_singular_shifts _

/-- Outside the finite exceptional set, the perturbed system has at most the product of
the equation degree bounds as its number of common zeros. -/
theorem perturbed_zeroLocus_card_le {f : σ → MvPolynomial σ K} {D : σ → ℕ}
    (hdegree : ∀ i, (f i).totalDegree ≤ D i) {ε : K}
    (hε : ε ∉ exceptionalParameters f D) :
    (MvPolynomial.zeroLocus K (perturbationIdeal f D ε)).Finite ∧
      Nat.card (MvPolynomial.zeroLocus K (perturbationIdeal f D ε)) ≤ ∏ i, D i := by
  have := finite_perturbation_quotient hdegree ε hε
  exact ⟨finite_zeroLocus _, (card_zeroLocus_le_finrank _).trans
    (finrank_perturbation_quotient_le hdegree ε hε)⟩

omit [Fintype σ] [DecidableEq σ] in
/-- The zero locus of the generated perturbation ideal is precisely the simultaneous
vanishing set of the perturbed equations. -/
theorem mem_perturbation_zeroLocus (f : σ → MvPolynomial σ K) (D : σ → ℕ) (ε : K)
    (x : σ → K) :
    x ∈ MvPolynomial.zeroLocus K (perturbationIdeal f D ε) ↔
      ∀ i, MvPolynomial.aeval x (diagonalPerturbation f D ε i) = 0 := by
  rw [perturbationIdeal, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range]

end PolynomialSystems
