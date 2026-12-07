import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryRestricted
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignTensor.Matrix

/-! # The inserted zero rows do not change any retained tensor query -/

namespace PolynomialSystems

open Matrix Submodule RelativizedClasses

/-- Embedding a matrix's rows in order and inserting zero rows preserves the greedy retention
decisions on its original rows. -/
theorem retainQueryRow_zeroPad {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin p) (Fin n) ℚ) (f : Fin p → Fin m)
    (hf : StrictMono f) (hRead : ∀ i, A.row (f i) = B.row i)
    (hZero : ∀ i, i ∉ Set.range f → A.row i = 0) (i : Fin p) :
    retainQueryRow A (f i) ↔ retainQueryRow B i := by
  rw [retainQueryRow_iff_not_mem_earlier A (f i), retainQueryRow_iff_not_mem_earlier B i, hRead]
  have he : span ℚ (A.row '' {j | j.val < (f i).val}) =
      span ℚ (B.row '' {j | j.val < i.val}) := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      by_cases h : j ∈ Set.range f
      · obtain ⟨k, rfl⟩ := h
        rw [hRead]
        exact subset_span ⟨k, hf.lt_iff_lt.mp hj, rfl⟩
      · rw [hZero j h]
        exact Submodule.zero_mem _
    · apply span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      rw [← hRead]
      exact subset_span ⟨f j, hf hj, rfl⟩
  rw [he]

/-- List the compact candidate tensor in the larger physical row-major square. -/
def recoveryTensorRowEmbedding {l r left right : ℕ} (hl : l ≤ left) (hr : r ≤ right) :
    Fin (l * r) → Fin (left * right) :=
  fun i =>
    let child := (finProdFinEquiv : Fin l × Fin r ≃ Fin (l * r)).symm i
    signTensorLabel hl hr child.1 child.2

private theorem recoveryRowEmbedding_signTensorPair {l r left right : ℕ} (hl : l ≤ left)
    (hr : r ≤ right)
    (a : Fin l × Fin r) :
    signTensorPair (recoveryTensorRowEmbedding hl hr (finProdFinEquiv a)) =
      (a.1.castLE hl, a.2.castLE hr) := by
  unfold recoveryTensorRowEmbedding
  rw [Equiv.symm_apply_apply]
  exact (signTensorPairEquiv left right).apply_symm_apply _

/-- Embedding the smaller tensor rectangle into the padded rectangle preserves row-major order. -/
theorem recoveryTensorRowEmbedding_strictMono {l r left right : ℕ} (hl : l ≤ left) (hr : r
    ≤ right) :
    StrictMono (recoveryTensorRowEmbedding hl hr) := by
  intro i j hij
  let e : Fin l × Fin r ≃ Fin (l * r) := finProdFinEquiv
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  have hIndex (x : Fin l × Fin r) : (e x).val = x.1.val * r + x.2.val := by
    change x.2.val + r * x.1.val = _
    rw [Nat.mul_comm, Nat.add_comm]
  change (e a).val < (e b).val at hij
  rw [hIndex, hIndex] at hij
  have hLex := (tensorQueryEarlier_iff_radix_lt a b).mpr hij
  have hLex' : tensorQueryEarlier (a.1.castLE hl, a.2.castLE hr) (b.1.castLE hl,
    b.2.castLE hr) := by
    rcases hLex with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨congrArg (Fin.castLE hl) h, h'⟩
  have hout := (tensorQueryEarlier_iff_radix_lt _ _).mp hLex'
  change (recoveryTensorRowEmbedding hl hr (e a)).val < (recoveryTensorRowEmbedding hl hr (e b)).val
  simp only [recoveryTensorRowEmbedding, e, Equiv.symm_apply_apply]
  exact hout

/-- A padded tensor row lies in the embedding range exactly when its two components fit the original
rectangle. -/
theorem recoveryTensorRowEmbedding_range {l r left right : ℕ} (hl : l ≤ left) (hr : r ≤ right)
    (row : Fin (left * right)) :
    row ∈ Set.range (recoveryTensorRowEmbedding hl hr) ↔
      (signTensorPair row).1.val < l ∧ (signTensorPair row).2.val < r := by
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨a, rfl⟩ := (finProdFinEquiv : Fin l × Fin r ≃ Fin (l * r)).surjective i
    rw [recoveryRowEmbedding_signTensorPair]
    exact ⟨a.1.isLt, a.2.isLt⟩
  · intro h
    let a : Fin l × Fin r := (⟨(signTensorPair row).1.val, h.1⟩, ⟨(signTensorPair row).2.val, h.2⟩)
    refine ⟨finProdFinEquiv a, (signTensorPairEquiv left right).injective ?_⟩
    exact recoveryRowEmbedding_signTensorPair hl hr a

end PolynomialSystems
