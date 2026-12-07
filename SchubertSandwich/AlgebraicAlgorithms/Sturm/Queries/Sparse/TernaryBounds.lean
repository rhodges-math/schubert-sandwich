import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryAddress
import SchubertSandwich.PolynomialSystems.Elimination.DegreeMeasure
import SchubertSandwich.PolynomialSystems.Elimination.MagnitudeMeasure

/-! # Degree and weight of an addressed sparse moment polynomial -/

namespace PolynomialSystems

variable {R : Type*} [CommRing R] {m count B : ℕ}

/-- A product of sparse ternary slots has degree at most twice the input degree bound times the slot
count. -/
theorem sparseTernaryQueryProduct_degree_le (D : DegreeMeasure R)
    (input : Fin m → R) (word : Fin count → TernaryQuerySlot m)
    (h : ∀ i, D.degree (input i) ≤ B) :
    D.degree (sparseTernaryQueryProduct input word) ≤ count * (2 * B) := by
  unfold sparseTernaryQueryProduct
  apply (D.degree_prod_le _ _ (fun _ => 2 * B) ?_).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id])
  intro j _
  cases word j with
  | none => simp [sparseTernarySlotFactor, D.degree_one]
  | some slot =>
    obtain ⟨i, twice⟩ := slot
    rw [sparseTernarySlotFactor]
    exact (D.degree_pow _ _).trans (Nat.mul_le_mul (by cases twice <;> decide) (h i))

/-- The sparse product's weight is at most the input weight bound raised to twice the slot count. -/
theorem sparseTernaryQueryProduct_weight_le (D : MagnitudeMeasure R)
    (input : Fin m → R) (word : Fin count → TernaryQuerySlot m)
    (hB : 1 ≤ B) (h : ∀ i, D.weight (input i) ≤ B) :
    D.weight (sparseTernaryQueryProduct input word) ≤ B ^ (2 * count) := by
  unfold sparseTernaryQueryProduct
  apply (D.weight_prod_le _ _).trans
  calc
    _ ≤ ∏ _ : Fin count, B ^ 2 := by
      apply Finset.prod_le_prod
      intro j _
      cases word j with
      | none =>
        rw [sparseTernarySlotFactor, D.weight_one]
        exact Nat.one_le_pow _ _ hB
      | some slot =>
        obtain ⟨i, twice⟩ := slot
        rw [sparseTernarySlotFactor]
        exact (D.weight_pow_le _ _).trans
          ((Nat.pow_le_pow_left (h i) _).trans
            (Nat.pow_le_pow_right (by omega) (by cases twice <;> decide)))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

end PolynomialSystems
