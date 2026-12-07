import SchubertSandwich.RealAlgebraicSets.Roadmaps.ResidualBlockVectors
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Fixing a coefficient block of an integer polynomial -/

namespace PolynomialSystems

open MvPolynomial Finset

variable {K : Type*} [CommRing K] {m n : ℕ}

/-- Substituting the fixed coefficients keeps the remaining variables. -/
noncomputable def specializeCoefficientBlock (c : Fin m → K) :
    MvPolynomial (Fin (m + n)) ℤ →+* MvPolynomial (Fin n) K :=
  eval₂Hom (C.comp (Int.castRingHom K)) (prependVector (C ∘ c) n X)

/-- An original-block variable becomes a scalar. -/
@[simp] theorem specializeCoefficientBlock_X_original (c : Fin m → K) (i : Fin m) :
    specializeCoefficientBlock (n := n) c (X (originalIndex m n i)) = C (c i) := by
  simp only [specializeCoefficientBlock, eval₂Hom_X', prependVector_originalIndex,
    Function.comp_apply]

/-- A remaining variable keeps its index. -/
@[simp] theorem specializeCoefficientBlock_X_prepended (c : Fin m → K) (i : Fin n) :
    specializeCoefficientBlock c (X (prependedIndex m n i)) = X i := by
  simp only [specializeCoefficientBlock, eval₂Hom_X', prependVector_prependedIndex]

/-- A fully evaluated polynomial has the same value if the coefficients
are first substituted. -/
theorem eval_specializeCoefficientBlock (c : Fin m → K) (x : Fin n → K)
    (q : MvPolynomial (Fin (m + n)) ℤ) :
    eval x (specializeCoefficientBlock c q) =
      eval₂Hom (Int.castRingHom K) (prependVector c n x) q := by
  change ((eval x).comp (specializeCoefficientBlock c)) q = _
  rw [specializeCoefficientBlock, comp_eval₂Hom]
  have hC : (eval x).comp (C.comp (Int.castRingHom K)) = Int.castRingHom K := by
    ext i
    simp
  have hX : (fun i => eval x (prependVector (C ∘ c) n X i)) = prependVector c n x := by
    apply eq_of_blockCoordinates
    · intro i
      simp [Function.comp_apply]
    · intro i
      simp
  rw [hC, hX]

private theorem prependedIndex_injective : Function.Injective (prependedIndex m n) := by
  intro i j h
  apply Fin.ext
  simpa only [prependVector_prependedIndex] using
    congrArg (prependVector (fun _ : Fin m => (0 : ℕ)) n Fin.val) h

private theorem prependedIndex_ne_originalIndex (i : Fin n) (j : Fin m) :
    prependedIndex m n i ≠ originalIndex m n j := by
  intro h
  have he := congrArg (prependVector (fun _ : Fin m => true) n (fun _ : Fin n => false)) h
  simp at he

/-- Differentiation in a remaining variable commutes with fixing the
coefficient block. -/
theorem specializeCoefficientBlock_pderiv (c : Fin m → K) (i : Fin n)
    (q : MvPolynomial (Fin (m + n)) ℤ) :
    specializeCoefficientBlock c (pderiv (prependedIndex m n i) q) =
      pderiv i (specializeCoefficientBlock c q) := by
  classical
  have hX (l : Fin (m + n)) :
      specializeCoefficientBlock c (pderiv (prependedIndex m n i) (X l)) =
        pderiv i (specializeCoefficientBlock c (X l)) := by
    rcases mem_originalIndex_or_prependedIndex l with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [pderiv_X_of_ne (prependedIndex_ne_originalIndex i j).symm,
        specializeCoefficientBlock_X_original, pderiv_C, map_zero]
    · by_cases h : j = i
      · subst j
        rw [pderiv_X_self, map_one, specializeCoefficientBlock_X_prepended, pderiv_X_self]
      · have hn : prependedIndex m n j ≠ prependedIndex m n i :=
          fun he => h (prependedIndex_injective he)
        rw [pderiv_X_of_ne hn, specializeCoefficientBlock_X_prepended, pderiv_X_of_ne h, map_zero]
  induction q using MvPolynomial.induction_on with
  | C a => simp [specializeCoefficientBlock]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a j ha => simp only [pderiv_mul, map_add, map_mul, ha, hX j]

/-- A finite family of polynomials is an integer family after adjoining
one parameter for each displayed coefficient. This adds at most one
to each total degree. -/
theorem exists_int_coeffBlock_with_degree {a : ℕ} (P : Fin a → MvPolynomial (Fin n) K) :
    ∃ m : ℕ, ∃ c : Fin m → K, ∃ Q : Fin a → MvPolynomial (Fin (m + n)) ℤ,
      (∀ i, specializeCoefficientBlock c (Q i) = P i) ∧
      ∀ i, (Q i).totalDegree ≤ (P i).totalDegree + 1 := by
  classical
  let J := Σ i : Fin a, ↥(P i).support
  let m := Fintype.card J
  let e : Fin m ≃ J := (Fintype.equivFin J).symm
  let c (j : Fin m) := (P (e j).1).coeff (e j).2.val
  let Q (i : Fin a) : MvPolynomial (Fin (m + n)) ℤ :=
    ∑ u : ↥(P i).support, X (originalIndex m n (e.symm ⟨i, u⟩)) *
      ∏ j : Fin n, X (prependedIndex m n j) ^ (u.val j)
  refine ⟨m, c, Q, ?_, ?_⟩
  · intro i
    conv_rhs => rw [(P i).as_sum, ← Finset.sum_coe_sort (P i).support]
    simp only [Q, map_sum, map_mul, map_prod, map_pow, specializeCoefficientBlock_X_original,
      specializeCoefficientBlock_X_prepended]
    apply Finset.sum_congr rfl
    intro u _
    have hc : c (e.symm ⟨i, u⟩) = (P i).coeff u.val :=
      congrArg (fun z : J => (P z.1).coeff z.2.val) (e.apply_symm_apply ⟨i, u⟩)
    rw [hc, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  · intro i
    apply totalDegree_finsetSum_le
    intro u _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_X, Nat.add_comm 1]
    apply Nat.add_le_add_right
    apply (totalDegree_finsetProd _ _).trans
    refine (Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans_eq (by rw [totalDegree_X,
      mul_one])).trans ?_
    change ∑ j : Fin n, u.val j ≤ (P i).totalDegree
    rw [← Finsupp.degree_eq_sum]
    exact le_totalDegree u.property

/-- A finite polynomial family has a common integer coefficient block. -/
theorem exists_integer_coefficient_block {a : ℕ} (P : Fin a → MvPolynomial (Fin n) K) :
    ∃ m : ℕ, ∃ c : Fin m → K, ∃ Q : Fin a → MvPolynomial (Fin (m + n)) ℤ,
      ∀ i, specializeCoefficientBlock c (Q i) = P i := by
  obtain ⟨m, c, Q, hQ, _⟩ := exists_int_coeffBlock_with_degree P
  exact ⟨m, c, Q, hQ⟩

end PolynomialSystems
