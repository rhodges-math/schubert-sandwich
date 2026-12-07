import SchubertSandwich.PolynomialSystems.Roadmaps.PowerDeformation

/-! # Fixed-coordinate fibers of power deformations -/

namespace PolynomialSystems

open Finset MvPolynomial

variable {K ι κ σ : Type*} [CommRing K]

/-- Substitution by polynomials of degree at most one cannot raise total degree. -/
theorem totalDegree_aeval_le_of_linear_degree (s : σ → MvPolynomial κ K)
    (hs : ∀ i, (s i).totalDegree ≤ 1) (p : MvPolynomial σ K) :
    (aeval s p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  simp only [algebraMap_eq, totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  refine (sum_le_sum fun i _ => ?_).trans (le_totalDegree he)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e i) (hs i))

/-- Substitute constants for all coordinates indexed by the first summand. -/
noncomputable def fixCoordinates (fixed : ι → K) :
    MvPolynomial (ι ⊕ κ) K →ₐ[K] MvPolynomial κ K :=
  aeval (Sum.elim (C ∘ fixed) X)

/-- The specialized polynomial evaluates on the corresponding fiber. -/
@[simp] private theorem aeval_fixCoordinates (fixed : ι → K) (x : κ → K)
    (p : MvPolynomial (ι ⊕ κ) K) :
    aeval x (fixCoordinates fixed p) = aeval (Sum.elim fixed x) p := by
  change ((aeval x).comp (fixCoordinates fixed)) p = _
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  cases i <;> simp [fixCoordinates]

variable [Fintype ι] [Fintype κ]

end PolynomialSystems
