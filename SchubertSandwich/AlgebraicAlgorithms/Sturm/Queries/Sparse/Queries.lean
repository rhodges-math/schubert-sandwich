import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.Budget
import SchubertSandwich.PolynomialSystems.Elimination.SamplingProjectionTests

/-! # Uniform slots for polynomial products of sparse sign tests -/

namespace PolynomialSystems

open Polynomial

/-- A query lists the nonconstant factors of a sign monomial in fixed-width slots. -/
abbrev SparseSturmQuery (m D : ℕ) := Fin (sparseSturmSupport D) → Option (Fin 2 × Fin m)

variable {K : Type*} [CommRing K] {m D : ℕ}

/-- The Tarski product uses exponent one or two for a present factor. -/
noncomputable def sparseSturmPolynomial (tests : Fin m → Polynomial K) (query : SparseSturmQuery
    m D) :
    Polynomial K :=
  ∏ j, (query j).elim 1 (fun p => tests p.2 ^ (p.1.val + 1))

/-- The sparse query polynomial has degree at most twice the maximum test degree times the support
budget. -/
theorem sparseSturmPolynomial_degree_le (tests : Fin m → Polynomial K) (query : SparseSturmQuery
    m D)
    {G : ℕ} (hG : ∀ j, (tests j).natDegree ≤ G) :
    (sparseSturmPolynomial tests query).natDegree ≤ sparseSturmSupport D * (2 * G) := by
  unfold sparseSturmPolynomial
  refine (natDegree_prod_le Finset.univ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (sparseSturmSupport D), 2 * G := by
      apply Finset.sum_le_sum
      intro j _
      cases h : query j with
      | none => simp only [Option.elim, natDegree_one, Nat.zero_le]
      | some p =>
        refine natDegree_pow_le.trans ?_
        have h2 : p.1.val + 1 ≤ 2 := p.1.isLt
        exact Nat.mul_le_mul h2 (hG p.2)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id]

end PolynomialSystems
