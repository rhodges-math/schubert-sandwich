import SchubertSandwich.Permanents.WeightedLabels

/-! # Entries of a binary edge gadget

The old matrix keeps its entries except at the selected edge, whose direct edge is
the lowest digit. The remaining digits enter the private prefixes; the two branches
connect each prefix to the preceding prefix or the original target.
-/

namespace Permanents

/-- Among original vertices the expanded edge is precisely its lowest binary digit. -/
theorem binaryEdgeExpansion_old_old {ι : Type*} [DecidableEq ι] (bits : List Bool)
    (A : Matrix ι ι ℕ) (target source i j : ι) :
    binaryEdgeExpansion bits A target source
      (binaryExpansionInclusion bits.length i) (binaryExpansionInclusion bits.length j) =
      if i = target ∧ j = source then (bits.headD false).toNat else A i j := by
  induction bits generalizing ι with
  | nil =>
    change (A.updateRow target (Function.update (A target) source 0)) i j = _
    by_cases hi : i = target
    · subst i
      rw [Matrix.updateRow_self]
      by_cases hj : j = source <;> simp [hj]
    · rw [show (A.updateRow target (Function.update (A target) source 0)) i = A i from
        Matrix.updateRow_ne hi]
      simp [hi]
  | cons bit bits ih =>
    change binaryEdgeExpansion bits
      (binaryEdgeStep A target source (if bit then 1 else 0) 0)
      (some (some none)) (some (some (some source)))
      (binaryExpansionInclusion bits.length (some (some (some i))))
      (binaryExpansionInclusion bits.length (some (some (some j)))) = _
    rw [ih]
    simp only [Option.some.injEq, reduceCtorEq, false_and, ite_false]
    simp only [binaryEdgeStep, oneOutMatrix, Matrix.updateRow_apply, Function.update_apply,
      List.headD_cons]
    by_cases hi : i = target
    · subst i
      by_cases hj : j = source <;> cases bit <;> simp [hj]
    · simp [hi]

/-- A private branch enters the original target only at the lowest stage. -/
theorem binaryEdgeExpansion_old_private {ι : Type*} [DecidableEq ι] (bits : List Bool)
    (A : Matrix ι ι ℕ) (target source i : ι) (stage : Fin bits.length) (part : Fin 3) :
    binaryEdgeExpansion bits A target source (binaryExpansionInclusion bits.length i)
      ((binaryExpansionLabels bits.length).symm (.inr (stage, part))) =
      if i = target ∧ stage.val = 0 ∧ 0 < part.val then 1 else 0 := by
  induction bits generalizing ι with
  | nil => exact Fin.elim0 stage
  | cons bit bits ih =>
    refine Fin.cases ?_ (fun stage => ?_) stage
    · refine (congrArg (fun col : BinaryExpansionIndex ι (bits.length + 1) =>
        binaryEdgeExpansion (bit :: bits) A target source
          (binaryExpansionInclusion (bits.length + 1) i) col)
        (binaryExpansionLabels_symm_zero (ι := ι) bits.length part)).trans ?_
      change binaryEdgeExpansion bits
        (binaryEdgeStep A target source (if bit then 1 else 0) 0)
        (some (some none)) (some (some (some source)))
        (binaryExpansionInclusion bits.length (some (some (some i))))
        (binaryExpansionInclusion bits.length (tripleLabelEquiv.symm (.inr part))) = _
      rw [binaryEdgeExpansion_old_old]
      fin_cases part <;>
        simp [tripleLabelEquiv, binaryEdgeStep, oneOutMatrix]
    · refine (congrArg (fun col : BinaryExpansionIndex ι (bits.length + 1) =>
        binaryEdgeExpansion (bit :: bits) A target source
          (binaryExpansionInclusion (bits.length + 1) i) col)
        (binaryExpansionLabels_symm_succ (ι := ι) bits.length stage part)).trans ?_
      change binaryEdgeExpansion bits
        (binaryEdgeStep A target source (if bit then 1 else 0) 0)
        (some (some none)) (some (some (some source)))
        (binaryExpansionInclusion bits.length (some (some (some i))))
        ((binaryExpansionLabels bits.length).symm (.inr (stage, part))) = _
      rw [ih]
      simp

/-- A higher digit enters its prefix directly from the original source. -/
theorem binaryEdgeExpansion_private_old {ι : Type*} [DecidableEq ι] (bits : List Bool)
    (A : Matrix ι ι ℕ) (target source j : ι) (stage : Fin bits.length) (part : Fin 3) :
    binaryEdgeExpansion bits A target source
      ((binaryExpansionLabels bits.length).symm (.inr (stage, part)))
      (binaryExpansionInclusion bits.length j) =
      if part = 0 ∧ j = source then ((bits[stage.val + 1]?).getD false).toNat else 0 := by
  induction bits generalizing ι with
  | nil => exact Fin.elim0 stage
  | cons bit bits ih =>
    refine Fin.cases ?_ (fun stage => ?_) stage
    · refine (congrArg (fun row : BinaryExpansionIndex ι (bits.length + 1) =>
        binaryEdgeExpansion (bit :: bits) A target source row
          (binaryExpansionInclusion (bits.length + 1) j))
        (binaryExpansionLabels_symm_zero (ι := ι) bits.length part)).trans ?_
      change binaryEdgeExpansion bits
        (binaryEdgeStep A target source (if bit then 1 else 0) 0)
        (some (some none)) (some (some (some source)))
        (binaryExpansionInclusion bits.length (tripleLabelEquiv.symm (.inr part)))
        (binaryExpansionInclusion bits.length (some (some (some j)))) = _
      rw [binaryEdgeExpansion_old_old]
      fin_cases part <;>
        simp [tripleLabelEquiv, binaryEdgeStep, oneOutMatrix, List.head?_eq_getElem?]
    · refine (congrArg (fun row : BinaryExpansionIndex ι (bits.length + 1) =>
        binaryEdgeExpansion (bit :: bits) A target source row
          (binaryExpansionInclusion (bits.length + 1) j))
        (binaryExpansionLabels_symm_succ (ι := ι) bits.length stage part)).trans ?_
      change binaryEdgeExpansion bits
        (binaryEdgeStep A target source (if bit then 1 else 0) 0)
        (some (some none)) (some (some (some source)))
        ((binaryExpansionLabels bits.length).symm (.inr (stage, part)))
        (binaryExpansionInclusion bits.length (some (some (some j)))) = _
      rw [ih]
      simp [Nat.add_assoc]

end Permanents
