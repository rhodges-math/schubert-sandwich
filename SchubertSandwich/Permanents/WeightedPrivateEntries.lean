import SchubertSandwich.Permanents.WeightedEntries

/-! # Adjacency among private binary-gadget vertices

Each private vertex has its unused loop. A prefix has two outgoing branch edges,
and the branches return to the preceding prefix, or to the original target at stage zero.
-/

namespace Permanents

/-- The private block consists exactly of loops, doubled branches and preceding-stage returns. -/
theorem binaryEdgeExpansion_private_private {ι : Type*} [DecidableEq ι] (bits : List Bool)
    (A : Matrix ι ι ℕ) (target source : ι) (row col : Fin bits.length) (p q : Fin 3) :
    binaryEdgeExpansion bits A target source
      ((binaryExpansionLabels bits.length).symm (.inr (row, p)))
      ((binaryExpansionLabels bits.length).symm (.inr (col, q))) =
      if (row.val = col.val ∧ p = q) ∨
        (row.val = col.val ∧ q = 0 ∧ p ≠ 0) ∨
        (p = 0 ∧ col.val = row.val + 1 ∧ q ≠ 0) then 1 else 0 := by
  induction bits generalizing ι with
  | nil => exact Fin.elim0 row
  | cons bit bits ih =>
    let expand : BinaryExpansionIndex ι (bits.length + 1) →
        BinaryExpansionIndex ι (bits.length + 1) → ℕ :=
      binaryEdgeExpansion (bit :: bits) A target source
    change expand ((binaryExpansionLabels (bits.length + 1)).symm (.inr (row, p)))
      ((binaryExpansionLabels (bits.length + 1)).symm (.inr (col, q))) = _
    refine Fin.cases ?_ (fun row => ?_) row
    · refine Fin.cases ?_ (fun col => ?_) col
      · rw [binaryExpansionLabels_symm_zero, binaryExpansionLabels_symm_zero]
        change binaryEdgeExpansion bits
          (binaryEdgeStep A target source (if bit then 1 else 0) 0)
          (some (some none)) (some (some (some source)))
          (binaryExpansionInclusion bits.length (tripleLabelEquiv.symm (.inr p)))
          (binaryExpansionInclusion bits.length (tripleLabelEquiv.symm (.inr q))) = _
        rw [binaryEdgeExpansion_old_old]
        fin_cases p <;> fin_cases q <;>
          simp [tripleLabelEquiv, binaryEdgeStep, oneOutMatrix]
      · rw [binaryExpansionLabels_symm_zero, binaryExpansionLabels_symm_succ]
        change binaryEdgeExpansion bits
          (binaryEdgeStep A target source (if bit then 1 else 0) 0)
          (some (some none)) (some (some (some source)))
          (binaryExpansionInclusion bits.length (tripleLabelEquiv.symm (.inr p)))
          ((binaryExpansionLabels bits.length).symm (.inr (col, q))) = _
        rw [binaryEdgeExpansion_old_private]
        fin_cases p <;> fin_cases q <;> simp [tripleLabelEquiv]
    · refine Fin.cases ?_ (fun col => ?_) col
      · rw [binaryExpansionLabels_symm_succ, binaryExpansionLabels_symm_zero]
        change binaryEdgeExpansion bits
          (binaryEdgeStep A target source (if bit then 1 else 0) 0)
          (some (some none)) (some (some (some source)))
          ((binaryExpansionLabels bits.length).symm (.inr (row, p)))
          (binaryExpansionInclusion bits.length (tripleLabelEquiv.symm (.inr q))) = _
        rw [binaryEdgeExpansion_private_old]
        fin_cases p <;> fin_cases q <;> simp [tripleLabelEquiv]
      · rw [binaryExpansionLabels_symm_succ, binaryExpansionLabels_symm_succ]
        change binaryEdgeExpansion bits
          (binaryEdgeStep A target source (if bit then 1 else 0) 0)
          (some (some none)) (some (some (some source)))
          ((binaryExpansionLabels bits.length).symm (.inr (row, p)))
          ((binaryExpansionLabels bits.length).symm (.inr (col, q))) = _
        rw [ih]
        simp only [Fin.val_succ, Nat.add_right_cancel_iff]

end Permanents
