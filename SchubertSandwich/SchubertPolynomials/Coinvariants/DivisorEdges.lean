import SchubertSandwich.SchubertPolynomials.Coinvariants.Divisors

/-! # Transposition-labelled divisor matrices

An ordered crossing transposition is determined by its two endpoint
permutations. Reindexing the finite Monk matrix by its transpositions gives
the edge-labelled formula, including the empty and full initial sums.
-/

namespace SchubertPolynomial

open Schubert.FinPermutation MvPolynomial
open scoped Classical BigOperators

/-- The finite Monk sum can be indexed by ordered crossing transpositions. -/
theorem coinvariantDivisor_mul_basis_edges
    {R : Type*} [CommRing R] {n : ℕ} (cut : Fin (n - 1)) (u : Equiv.Perm (Fin n)) :
    coinvariantDivisor R cut * coinvariantSchubertBasis R n u =
      ∑ edge : Fin n × Fin n, if MonkStep cut u edge then
        coinvariantSchubertBasis R n (u * Equiv.swap edge.1 edge.2) else 0 := by
  rw [coinvariantDivisor_mul_basis, ← Finset.sum_filter, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun edge _ => u * Equiv.swap edge.1 edge.2)
  · intro edge hedge
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨edge, (Finset.mem_filter.mp hedge).2, rfl⟩⟩
  · intro first hfirst second hsecond he
    have hf := (Finset.mem_filter.mp hfirst).2
    have hs := (Finset.mem_filter.mp hsecond).2
    exact ordered_swap_injective hf.1 hs.1 (mul_left_cancel he)
  · intro y hy
    obtain ⟨edge, hstep, he⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨edge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩, he.symm⟩
  · intro edge _
    rfl

/-- Every bounded initial sum has the edge-labelled crossing-cover multiplication formula. -/
theorem coinvariantInitialSum_mul_basis_edges
    {R : Type*} [CommRing R] {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (u : Equiv.Perm (Fin n)) :
    Ideal.Quotient.mk (symmetricIdeal R n) (finiteInitialSum R n m) *
        coinvariantSchubertBasis R n u =
      ∑ edge : Fin n × Fin n,
        if edge.1 < edge.2 ∧ length (u * Equiv.swap edge.1 edge.2) = length u + 1 ∧
            edge.1.val < m ∧ m ≤ edge.2.val then
          coinvariantSchubertBasis R n (u * Equiv.swap edge.1 edge.2) else 0 := by
  by_cases hzero : m = 0
  · subst m
    simp only [finiteInitialSum_zero, map_zero, zero_mul, Nat.not_lt_zero,
      false_and, and_false, ite_false, Finset.sum_const_zero]
  by_cases hfull : m = n
  · subst m
    rw [coinvariant_full_initialSum, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro edge _
    apply ite_eq_right
    intro he
    have := edge.2.isLt
    omega
  let cut : Fin (n - 1) := ⟨m - 1, by omega⟩
  have hcut : cut.val + 1 = m := by dsimp [cut]; omega
  have h := coinvariantDivisor_mul_basis_edges (R := R) cut u
  change Ideal.Quotient.mk (symmetricIdeal R n)
    (finiteInitialSum R n (cut.val + 1)) * coinvariantSchubertBasis R n u = _ at h
  rw [hcut] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro edge _
  have he : MonkStep cut u edge ↔
      edge.1 < edge.2 ∧ length (u * Equiv.swap edge.1 edge.2) = length u + 1 ∧
        edge.1.val < m ∧ m ≤ edge.2.val := by
    constructor
    · rintro ⟨horder, hleft, hright, hlength⟩
      exact ⟨horder, hlength, by omega, by omega⟩
    · rintro ⟨horder, hlength, hleft, hright⟩
      exact ⟨horder, by omega, by omega, hlength⟩
  exact ite_congr (propext he) (fun _ => rfl) (fun _ => rfl)

private theorem crossingIndicator_difference {n : ℕ} (i : Fin n) (edge : Fin n × Fin n)
    (horder : edge.1 < edge.2) :
    (if edge.1.val < i.val + 1 ∧ i.val + 1 ≤ edge.2.val then (1 : ℤ) else 0) -
        (if edge.1.val < i.val ∧ i.val ≤ edge.2.val then 1 else 0) =
      (if i = edge.1 then 1 else 0) - (if i = edge.2 then 1 else 0) := by
  have hlt : edge.1.val < edge.2.val := horder
  by_cases hleft : i = edge.1
  · subst i
    have hne : edge.1 ≠ edge.2 := ne_of_lt horder
    simp only [lt_self_iff_false, false_and, ite_false, ite_true, hne,
      Nat.lt_succ_self, Nat.succ_le_iff, hlt, and_self, sub_zero]
  by_cases hright : i = edge.2
  · subst i
    have hnot : ¬ edge.2.val + 1 ≤ edge.2.val := by omega
    simp only [hleft, ite_false, ite_true, le_refl, hlt, and_true,
      hnot, and_false, zero_sub]
  have hleftVal : i.val ≠ edge.1.val := fun he => hleft (Fin.ext he)
  have hrightVal : i.val ≠ edge.2.val := fun he => hright (Fin.ext he)
  have hcross : (edge.1.val < i.val + 1 ∧ i.val + 1 ≤ edge.2.val) ↔
      (edge.1.val < i.val ∧ i.val ≤ edge.2.val) := by omega
  have he : (if edge.1.val < i.val + 1 ∧ i.val + 1 ≤ edge.2.val then (1 : ℤ) else 0) =
      (if edge.1.val < i.val ∧ i.val ≤ edge.2.val then 1 else 0) :=
    ite_congr (propext hcross) (fun _ => rfl) (fun _ => rfl)
  rw [he]
  simp only [hleft, hright, ite_false, sub_self]

/-- Multiplication by a variable is the signed transposition-root matrix. -/
theorem coinvariantVariable_mul_basis_edges {n : ℕ} (i : Fin n)
    (u : Equiv.Perm (Fin n)) :
    Ideal.Quotient.mk (symmetricIdeal ℤ n) (X i) * coinvariantSchubertBasis ℤ n u =
      ∑ edge : Fin n × Fin n,
        if edge.1 < edge.2 ∧ length (u * Equiv.swap edge.1 edge.2) = length u + 1 then
          ((if i = edge.1 then (1 : ℤ) else 0) - (if i = edge.2 then 1 else 0)) •
            coinvariantSchubertBasis ℤ n (u * Equiv.swap edge.1 edge.2)
        else 0 := by
  have hvar : Ideal.Quotient.mk (symmetricIdeal ℤ n) (X i) =
      Ideal.Quotient.mk (symmetricIdeal ℤ n) (finiteInitialSum ℤ n (i.val + 1)) -
        Ideal.Quotient.mk (symmetricIdeal ℤ n) (finiteInitialSum ℤ n i.val) := by
    rw [finiteInitialSum_succ, map_add, add_sub_cancel_left]
  rw [hvar, sub_mul,
    coinvariantInitialSum_mul_basis_edges (i.val + 1) (by omega),
    coinvariantInitialSum_mul_basis_edges i.val (by omega), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro edge _
  by_cases hg : edge.1 < edge.2 ∧ length (u * Equiv.swap edge.1 edge.2) = length u + 1
  · have horder := hg.1
    have hlength := hg.2
    simp only [horder, hlength, true_and, ite_true]
    rw [← crossingIndicator_difference i edge horder, sub_smul]
    simp only [ite_smul, one_smul, zero_smul]
  · have hg' : ¬ edge.1 < edge.2 ∨
        ¬ length (u * Equiv.swap edge.1 edge.2) = length u + 1 := not_and_or.mp hg
    rcases hg' with horder | hlength
    · simp only [horder, false_and, ite_false, sub_self]
    · simp only [hlength, false_and, and_false, ite_false, sub_self]

end SchubertPolynomial
