import SchubertSandwich.SchubertPolynomials.Coinvariants.DivisorEdges
import SchubertSandwich.SchubertPolynomials.Products.ElementaryQuadratic
import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsBase

/-! # Divisor and variable matrices with signed root labels

The edge-labelled Monk formula gives the cut indicator matrix. Differences
of consecutive initial sums give the signed endpoint-root matrix for each
variable. Squaring these matrices gives the two-step weights of the
quadratic elementary operator.
-/

namespace SchubertPolynomial

open Schubert.FinPermutation MvPolynomial
open scoped Classical BigOperators

/-- A divisor acts by the crossing indicator on each upward transposition. -/
theorem coinvariantDivisor_mul_basis_roots {n : ℕ} (cut : Fin (n - 1))
    (u : Equiv.Perm (Fin n)) :
    coinvariantDivisor ℤ cut * coinvariantSchubertBasis ℤ n u =
      ∑ edge : Fin n × Fin n, if UpwardSwap u edge then crossingEntry cut edge •
        coinvariantSchubertBasis ℤ n (u * Equiv.swap edge.1 edge.2) else 0 := by
  rw [coinvariantDivisor_mul_basis_edges]
  apply Finset.sum_congr rfl
  intro edge _
  by_cases hu : UpwardSwap u edge
  · rw [ite_eq_left hu]
    by_cases hc : edge.1.val ≤ cut.val ∧ cut.val < edge.2.val
    · have hm : MonkStep cut u edge := ⟨hu.1, hc.1, hc.2, hu.2⟩
      rw [ite_eq_left hm]
      simp only [crossingEntry, ite_eq_left hc, one_smul]
    · have hm : ¬ MonkStep cut u edge := fun h => hc ⟨h.2.1, h.2.2.1⟩
      rw [ite_eq_right hm]
      simp only [crossingEntry, ite_eq_right hc, zero_smul]
  · have hm : ¬ MonkStep cut u edge := fun h => hu ⟨h.1, h.2.2.2⟩
    rw [ite_eq_right hm, ite_eq_right hu]

/-- A variable acts by the signed endpoint coordinate of each upward-transposition root. -/
theorem coinvariantVariable_mul_basis_roots {n : ℕ} (i : Fin n)
    (u : Equiv.Perm (Fin n)) :
    Ideal.Quotient.mk (symmetricIdeal ℤ n) (X i) * coinvariantSchubertBasis ℤ n u =
      ∑ edge : Fin n × Fin n, if UpwardSwap u edge then rootEntry i edge •
        coinvariantSchubertBasis ℤ n (u * Equiv.swap edge.1 edge.2) else 0 := by
  rw [coinvariantVariable_mul_basis_edges]
  apply Finset.sum_congr rfl
  intro edge _
  by_cases hu : UpwardSwap u edge
  · have hliteral : edge.1 < edge.2 ∧
        length (u * Equiv.swap edge.1 edge.2) = length u + 1 := hu
    rw [ite_eq_left hliteral, ite_eq_left hu]
    rfl
  · have hliteral : ¬ (edge.1 < edge.2 ∧
        length (u * Equiv.swap edge.1 edge.2) = length u + 1) := hu
    rw [ite_eq_right hliteral, ite_eq_right hu]

private theorem square_mul_of_expansion
    {R A S E : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype E]
    (value : S → A) (step : S → E → S) (coefficient : S → E → R) (op : A)
    (hmul : ∀ s, op * value s = ∑ e, coefficient s e • value (step s e)) (s : S) :
    op ^ 2 * value s =
      ∑ e, ∑ f, (coefficient s e * coefficient (step s e) f) •
        value (step (step s e) f) := by
  rw [pow_two, mul_assoc, hmul, Finset.mul_sum]
  simp_rw [mul_smul_comm, hmul, Finset.smul_sum, smul_smul]

private theorem square_coordinate_of_expansion
    {R A S E : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype E]
    (basis : Module.Basis S R A) (step : S → E → S)
    (coefficient : S → E → R) (op : A)
    (hmul : ∀ s, op * basis s = ∑ e, coefficient s e • basis (step s e)) (s w : S) :
    basis.repr (op ^ 2 * basis s) w =
      ∑ e, ∑ f, (coefficient s e * coefficient (step s e) f) *
        (if step (step s e) f = w then 1 else 0) := by
  rw [square_mul_of_expansion basis step coefficient op hmul s]
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]

private theorem square_root_coordinates {n : ℕ}
    (weight : (Fin n × Fin n) → ℤ) (op : Coinvariant ℤ n)
    (hmul : ∀ u : Equiv.Perm (Fin n),
      op * coinvariantSchubertBasis ℤ n u =
        ∑ edge : Fin n × Fin n, if UpwardSwap u edge then weight edge •
          coinvariantSchubertBasis ℤ n (u * Equiv.swap edge.1 edge.2) else 0)
    (u w : Equiv.Perm (Fin n)) :
    (coinvariantSchubertBasis ℤ n).repr (op ^ 2 * coinvariantSchubertBasis ℤ n u) w =
      ∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
        if UpwardSwap u e ∧ UpwardSwap (u * Equiv.swap e.1 e.2) f ∧
            w = (u * Equiv.swap e.1 e.2) * Equiv.swap f.1 f.2 then
          weight e * weight f else 0 := by
  let step : Equiv.Perm (Fin n) → (Fin n × Fin n) → Equiv.Perm (Fin n) :=
    fun x edge => x * Equiv.swap edge.1 edge.2
  let coefficient : Equiv.Perm (Fin n) → (Fin n × Fin n) → ℤ :=
    fun x edge => if UpwardSwap x edge then weight edge else 0
  have hmul' (x : Equiv.Perm (Fin n)) :
      op * coinvariantSchubertBasis ℤ n x =
        ∑ edge : Fin n × Fin n,
          coefficient x edge • coinvariantSchubertBasis ℤ n (step x edge) := by
    simpa only [coefficient, step, ite_smul, zero_smul] using hmul x
  rw [square_coordinate_of_expansion (coinvariantSchubertBasis ℤ n)
    step coefficient op hmul' u w]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  by_cases he : UpwardSwap u e <;>
    by_cases hf : UpwardSwap (u * Equiv.swap e.1 e.2) f <;>
    by_cases hw : w = (u * Equiv.swap e.1 e.2) * Equiv.swap f.1 f.2 <;>
    simp [coefficient, step, he, hf, hw, eq_comm]

/-- Squaring a divisor sums products of crossing indicators over two upward edges. -/
theorem coinvariantDivisor_sq_coordinates {n : ℕ} (cut : Fin (n - 1))
    (u w : Equiv.Perm (Fin n)) :
    (coinvariantSchubertBasis ℤ n).repr
        ((coinvariantDivisor ℤ cut) ^ 2 * coinvariantSchubertBasis ℤ n u) w =
      ∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
        if UpwardSwap u e ∧ UpwardSwap (u * Equiv.swap e.1 e.2) f ∧
            w = (u * Equiv.swap e.1 e.2) * Equiv.swap f.1 f.2 then
          crossingEntry cut e * crossingEntry cut f else 0 := by
  exact square_root_coordinates (crossingEntry cut) (coinvariantDivisor ℤ cut)
    (coinvariantDivisor_mul_basis_roots cut) u w

/-- Squaring a variable sums products of its signed root entries over two upward edges. -/
theorem coinvariantVariable_sq_coordinates {n : ℕ} (i : Fin n)
    (u w : Equiv.Perm (Fin n)) :
    (coinvariantSchubertBasis ℤ n).repr
        ((Ideal.Quotient.mk (symmetricIdeal ℤ n) (X i)) ^ 2 *
          coinvariantSchubertBasis ℤ n u) w =
      ∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
        if UpwardSwap u e ∧ UpwardSwap (u * Equiv.swap e.1 e.2) f ∧
            w = (u * Equiv.swap e.1 e.2) * Equiv.swap f.1 f.2 then
          rootEntry i e * rootEntry i f else 0 := by
  exact square_root_coordinates (rootEntry i)
    (Ideal.Quotient.mk (symmetricIdeal ℤ n) (X i))
    (coinvariantVariable_mul_basis_roots i) u w

end SchubertPolynomial
