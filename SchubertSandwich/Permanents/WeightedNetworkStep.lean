import SchubertSandwich.Permanents.WeightedNetworkBlocks

/-! # One edge-replacement step in the partial network

The last private block is exactly the recursively constructed binary gadget. Its label
equivalence preserves old vertices and sends its stages to the newly appended block.
-/

namespace Permanents

/-- Identify the recursive edge expansion with the next partial network's vertex set. -/
def weightedNetworkStepEquiv {n : ℕ} (W count : ℕ) (hcount : count + 1 ≤ n * n)
    (A : Matrix (Fin n) (Fin n) ℕ) :
    BinaryExpansionIndex (WeightedNetworkVertex n W count)
      (Nat.toBitsLE W (A (weightedNetworkEdge hcount (Fin.last count)).1
        (weightedNetworkEdge hcount (Fin.last count)).2)).length ≃
      WeightedNetworkVertex n W (count + 1) :=
  (binaryExpansionLabels _).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr
      (finCongr (Nat.length_toBitsLE W _)) (Equiv.refl (Fin 3)))).trans weightedNetworkLast.symm)

private theorem networkStep_label_entry {n : ℕ} (W count : ℕ)
    (hcount : count + 1 ≤ n * n) (A : Matrix (Fin n) (Fin n) ℕ) :
    let ij := weightedNetworkEdge hcount (Fin.last count)
    let bits := Nat.toBitsLE W (A ij.1 ij.2)
    ∀ row col : WeightedNetworkVertex n W count ⊕ (Fin bits.length × Fin 3),
      weightedNetworkMatrix W (count + 1) hcount A
          (weightedNetworkStepEquiv W count hcount A ((binaryExpansionLabels _).symm row))
          (weightedNetworkStepEquiv W count hcount A ((binaryExpansionLabels _).symm col)) =
        binaryEdgeExpansion bits (weightedNetworkMatrix W count (by omega) A)
          (.inl ij.1) (.inl ij.2) ((binaryExpansionLabels _).symm row)
          ((binaryExpansionLabels _).symm col) := by
  dsimp only
  let ij := weightedNetworkEdge hcount (Fin.last count)
  let bits := Nat.toBitsLE W (A ij.1 ij.2)
  let old := weightedNetworkMatrix W count (show count ≤ n * n by omega) A
  let L := binaryExpansionLabels (ι := WeightedNetworkVertex n W count) bits.length
  let B : BinaryExpansionIndex (WeightedNetworkVertex n W count) bits.length →
      BinaryExpansionIndex (WeightedNetworkVertex n W count) bits.length → ℕ :=
    binaryEdgeExpansion bits old (.inl ij.1) (.inl ij.2)
  let New : WeightedNetworkVertex n W (count + 1) →
      WeightedNetworkVertex n W (count + 1) → ℕ := weightedNetworkMatrix W (count + 1) hcount A
  intro row col
  change New (weightedNetworkStepEquiv W count hcount A (L.symm row))
    (weightedNetworkStepEquiv W count hcount A (L.symm col)) = B (L.symm row) (L.symm col)
  simp only [weightedNetworkStepEquiv, L, bits, ij, Equiv.trans_apply, Equiv.apply_symm_apply]
  cases row with
  | inl row =>
    cases col with
    | inl col =>
      have hr := (congrArg₂ B (binaryExpansionLabels_symm_old bits.length row)
        (binaryExpansionLabels_symm_old bits.length col)).trans
        (binaryEdgeExpansion_old_old bits old (.inl ij.1) (.inl ij.2) row col)
      exact (weightedNetwork_old_block W count hcount A row col).trans hr.symm
    | inr col =>
      rcases col with ⟨stage, part⟩
      have hr := (congrArg (fun row => B row (L.symm (.inr (stage, part))))
        (binaryExpansionLabels_symm_old bits.length row)).trans
        (binaryEdgeExpansion_old_private bits old (.inl ij.1) (.inl ij.2) row stage part)
      have hl : New (weightedNetworkLast.symm (.inl row))
          (weightedNetworkLast.symm (.inr (finCongr (Nat.length_toBitsLE W _) stage, part))) =
          if row = .inl ij.1 ∧ stage.val = 0 ∧ 0 < part.val then 1 else 0 := by
        simpa using weightedNetwork_old_new W count hcount A row
          (finCongr (Nat.length_toBitsLE W _) stage) part
      exact hl.trans hr.symm
  | inr row =>
    rcases row with ⟨stage, part⟩
    cases col with
    | inl col =>
      have hr := (congrArg (B (L.symm (.inr (stage, part))))
        (binaryExpansionLabels_symm_old bits.length col)).trans
        (binaryEdgeExpansion_private_old bits old (.inl ij.1) (.inl ij.2) col stage part)
      have hl : New (weightedNetworkLast.symm
          (.inr (finCongr (Nat.length_toBitsLE W _) stage, part)))
          (weightedNetworkLast.symm (.inl col)) =
          if part = 0 ∧ col = .inl ij.2 then ((bits[stage.val + 1]?).getD false).toNat else 0 := by
        simpa [bits, ij] using weightedNetwork_new_old W count hcount A col
          (finCongr (Nat.length_toBitsLE W _) stage) part
      exact hl.trans hr.symm
    | inr col =>
      rcases col with ⟨stage', part'⟩
      have hr := binaryEdgeExpansion_private_private bits old (.inl ij.1) (.inl ij.2)
        stage stage' part part'
      have hl : New (weightedNetworkLast.symm
          (.inr (finCongr (Nat.length_toBitsLE W _) stage, part)))
          (weightedNetworkLast.symm (.inr (finCongr (Nat.length_toBitsLE W _) stage', part'))) =
          if (stage.val = stage'.val ∧ part = part') ∨
            (stage.val = stage'.val ∧ part' = 0 ∧ part ≠ 0) ∨
            (part = 0 ∧ stage'.val = stage.val + 1 ∧ part' ≠ 0) then 1 else 0 := by
        simpa using weightedNetwork_new_new W count hcount A
          (finCongr (Nat.length_toBitsLE W _) stage)
          (finCongr (Nat.length_toBitsLE W _) stage') part part'
      exact hl.trans hr.symm

/-- The next partial network is the binary expansion of its next original entry. -/
theorem weightedNetwork_step_matrix {n : ℕ} (W count : ℕ) (hcount : count + 1 ≤ n * n)
    (A : Matrix (Fin n) (Fin n) ℕ) :
    let ij := weightedNetworkEdge hcount (Fin.last count)
    let bits := Nat.toBitsLE W (A ij.1 ij.2)
    (weightedNetworkMatrix W (count + 1) hcount A).submatrix
        (weightedNetworkStepEquiv W count hcount A) (weightedNetworkStepEquiv W count hcount A) =
      binaryEdgeExpansion bits (weightedNetworkMatrix W count (by omega) A)
        (.inl ij.1) (.inl ij.2) := by
  let ij := weightedNetworkEdge hcount (Fin.last count)
  let bits := Nat.toBitsLE W (A ij.1 ij.2)
  let L := binaryExpansionLabels (ι := WeightedNetworkVertex n W count) bits.length
  funext row col
  simpa only [L, bits, ij, Equiv.symm_apply_apply, Matrix.submatrix_apply] using
    networkStep_label_entry W count hcount A (L row) (L col)

end Permanents
