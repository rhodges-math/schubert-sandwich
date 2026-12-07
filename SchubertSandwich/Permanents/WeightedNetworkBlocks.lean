import SchubertSandwich.Permanents.WeightedNetwork

/-! # The four blocks of one partial-network extension

The next row-major entry is replaced by its lowest digit. The new private block is
attached only to that entry's source and target; all earlier private blocks are unchanged.
-/

namespace Permanents

/-- Decoding a processed entry preserves its row-major position. -/
theorem weightedNetworkEdge_code {n count : ℕ} (hcount : count ≤ n * n) (edge : Fin count) :
    (weightedNetworkEdge hcount edge).1.val * n +
      (weightedNetworkEdge hcount edge).2.val = edge.val := by
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply
    (⟨edge.val, lt_of_lt_of_le edge.isLt hcount⟩ : Fin (n * n)))
  change (weightedNetworkEdge hcount edge).2.val +
    n * (weightedNetworkEdge hcount edge).1.val = edge.val at h
  calc
    _ = (weightedNetworkEdge hcount edge).2.val +
        n * (weightedNetworkEdge hcount edge).1.val := by ac_rfl
    _ = _ := h

/-- The next target-source pair is characterized by its row-major code. -/
theorem weightedNetworkEdge_next_iff {n count : ℕ} (hcount : count + 1 ≤ n * n)
    (i j : Fin n) :
    (i = (weightedNetworkEdge hcount (Fin.last count)).1 ∧
      j = (weightedNetworkEdge hcount (Fin.last count)).2) ↔ i.val * n + j.val = count := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact weightedNetworkEdge_code hcount (Fin.last count)
  · intro hcode
    have hp : (i, j) = weightedNetworkEdge hcount (Fin.last count) := by
      apply finProdFinEquiv.injective
      unfold weightedNetworkEdge
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      change j.val + n * i.val = count
      calc
        _ = i.val * n + j.val := by ac_rfl
        _ = _ := hcode
    exact Prod.mk.inj hp

/-- The old block changes at exactly the next original matrix entry. -/
theorem weightedNetwork_old_block {n : ℕ} (W count : ℕ) (hcount : count + 1 ≤ n * n)
    (A : Matrix (Fin n) (Fin n) ℕ) (row col : WeightedNetworkVertex n W count) :
    weightedNetworkMatrix W (count + 1) hcount A
      (weightedNetworkLast.symm (.inl row)) (weightedNetworkLast.symm (.inl col)) =
      if row = .inl (weightedNetworkEdge hcount (Fin.last count)).1 ∧
          col = .inl (weightedNetworkEdge hcount (Fin.last count)).2 then
        ((Nat.toBitsLE W (A (weightedNetworkEdge hcount (Fin.last count)).1
          (weightedNetworkEdge hcount (Fin.last count)).2)).headD false).toNat
      else weightedNetworkMatrix W count (by omega) A row col := by
  rcases row with i | ⟨edge, stage, part⟩ <;>
    rcases col with j | ⟨edge', stage', part'⟩
  · by_cases hp : i = (weightedNetworkEdge hcount (Fin.last count)).1 ∧
        j = (weightedNetworkEdge hcount (Fin.last count)).2
    · obtain ⟨rfl, rfl⟩ := hp
      have hcode := weightedNetworkEdge_code hcount (Fin.last count)
      simp [weightedNetworkMatrix, weightedNetworkLast, hcode]
    · have hc : i.val * n + j.val ≠ count :=
        fun h => hp ((weightedNetworkEdge_next_iff hcount i j).mpr h)
      have hlt : i.val * n + j.val < count + 1 ↔ i.val * n + j.val < count := by omega
      simp [weightedNetworkMatrix, weightedNetworkLast, hp, hlt]
  · simp [weightedNetworkMatrix, weightedNetworkLast, weightedNetworkEdge_castSucc]
  · simp [weightedNetworkMatrix, weightedNetworkLast, weightedNetworkEdge_castSucc]
  · simp [weightedNetworkMatrix, weightedNetworkLast]

/-- New branch vertices enter only the next entry's original target. -/
theorem weightedNetwork_old_new {n : ℕ} (W count : ℕ) (hcount : count + 1 ≤ n * n)
    (A : Matrix (Fin n) (Fin n) ℕ) (row : WeightedNetworkVertex n W count)
    (stage : Fin W) (part : Fin 3) :
    weightedNetworkMatrix W (count + 1) hcount A
      (weightedNetworkLast.symm (.inl row)) (weightedNetworkLast.symm (.inr (stage, part))) =
      if row = .inl (weightedNetworkEdge hcount (Fin.last count)).1 ∧
        stage.val = 0 ∧ 0 < part.val then 1 else 0 := by
  cases row <;> simp [weightedNetworkMatrix, weightedNetworkLast]

/-- Higher digits enter the new prefixes only from the next entry's original source. -/
theorem weightedNetwork_new_old {n : ℕ} (W count : ℕ) (hcount : count + 1 ≤ n * n)
    (A : Matrix (Fin n) (Fin n) ℕ) (col : WeightedNetworkVertex n W count)
    (stage : Fin W) (part : Fin 3) :
    weightedNetworkMatrix W (count + 1) hcount A
      (weightedNetworkLast.symm (.inr (stage, part))) (weightedNetworkLast.symm (.inl col)) =
      if part = 0 ∧ col = .inl (weightedNetworkEdge hcount (Fin.last count)).2 then
        ((Nat.toBitsLE W (A (weightedNetworkEdge hcount (Fin.last count)).1
          (weightedNetworkEdge hcount (Fin.last count)).2))[stage.val + 1]?).getD false |>.toNat
      else 0 := by
  cases col with
  | inl j => simp [weightedNetworkMatrix, weightedNetworkLast]
  | inr vertex =>
    have hne : Fin.last count ≠ vertex.1.castSucc := by
      intro h
      have hv := congrArg Fin.val h
      have hi := vertex.1.isLt
      simp only [Fin.val_last, Fin.val_castSucc] at hv
      omega
    simp [weightedNetworkMatrix, weightedNetworkLast, hne]

/-- The new private block contains precisely its unit loops, branches and stage returns. -/
theorem weightedNetwork_new_new {n : ℕ} (W count : ℕ) (hcount : count + 1 ≤ n * n)
    (A : Matrix (Fin n) (Fin n) ℕ) (row col : Fin W) (p q : Fin 3) :
    weightedNetworkMatrix W (count + 1) hcount A
      (weightedNetworkLast.symm (.inr (row, p))) (weightedNetworkLast.symm (.inr (col, q))) =
      if (row.val = col.val ∧ p = q) ∨ (row.val = col.val ∧ q = 0 ∧ p ≠ 0) ∨
        (p = 0 ∧ col.val = row.val + 1 ∧ q ≠ 0) then 1 else 0 := by
  simp [weightedNetworkMatrix, weightedNetworkLast]

end Permanents
