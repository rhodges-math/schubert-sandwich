import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Split
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.NodeArm

/-! # Per-shape correctness of the node child schedule -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- **Node child.** For fixed parameters with all word and arm bounds in place, the node child
maps the record of every Valid node to the records of its padded children. -/
theorem nodeChild_node {select : ℕ → ℕ → ℕ → ℕ → LayerSchedule}
    {factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule}
    {budgetT : ℕ → ℕ → ℕ → ℕ → ℕ} {centerBits : ℕ → ℕ → ℕ → ℕ}
    {budgetF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {childBits : ℕ → ℕ → ℕ → ℕ → ℕ} {q r c m : ℕ}
    (hTs : SelectSpec select budgetT centerBits q r c)
    (hFs : FactorSpec factor budgetF childBits q r c m)
    {bound w Wb Db : ℕ} {Wf Df : ℕ → ℕ} (b : NeffRecursionBudget) (hbr : b.radiusBits = r)
    (hbc : b.clearanceBits = c) (hbm : b.matchingBits = m)
    (hqD : b.initialDegree < 2 ^ q) (hBq : bound < 2 ^ q) (h0 : 0 < bound) (hbw : bound ≤ w)
    (hcb : ∀ d, d ≤ b.initialDegree → centerBits d r c ≤ w)
    (hchb : ∀ d, d ≤ b.initialDegree → childBits d r c m ≤ bound)
    (hT : ∀ d, d ≤ b.initialDegree → budgetT d r c w < 2 ^ q)
    (hF : ∀ d, d ≤ b.initialDegree → budgetF d r c m w < 2 ^ q)
    (hWf : ∀ d k side, k < 2 ^ q → (factor q d k r c m side).width ≤ Wf d)
    (hDf : ∀ d k side, k < 2 ^ q → (factor q d k r c m side).depth ≤ Df d)
    (hWb : ∀ d, d < 2 ^ q → (nodeArm select factor q d r c m (Wf d) (Df d)).width ≤ Wb)
    (hDb : ∀ d, d < 2 ^ q → (nodeArm select factor q d r c m (Wf d) (Df d)).depth ≤ Db)
    (radius separation : ℝ) (P : ℚ[X]) (rec : GaussianScaledPolynomial)
    (hg : b.Guard radius separation) (hv : b.Valid radius separation P)
    (hrec : NeffNodeRecord b.initialDegree bound rec P) :
    ∃ left right : GaussianScaledPolynomial,
      NeffNodeRecord b.initialDegree bound left (neffPaddedChildren b.split P).1 ∧
      NeffNodeRecord b.initialDegree bound right (neffPaddedChildren b.split P).2 ∧
      ∀ i : Fin (2 * scaledPolynomialRecordWidth q),
        (nodeChild select factor q r c m Wf Df Wb Db).contents (scaledPolynomialRecordBits rec)
          (nodeChild select factor q r c m Wf Df Wb Db).depth i.val =
          carryInputs (scaledPolynomialRecordBits left) (scaledPolynomialRecordBits right) i := by
  have hP0 : P ≠ 0 := hv.monic.ne_zero
  have hdD : P.natDegree ≤ b.initialDegree := hrec.natDegree_le'
  have hdisp := fun i : Fin (2 * scaledPolynomialRecordWidth q) =>
    degreeDispatch_contents (fun d => nodeArm select factor q d r c m (Wf d) (Df d)) Wb Db
      (2 * scaledPolynomialRecordWidth q) (fun _ _ => rfl) (fun _ _ => rfl) hWb hDb hqD hBq hrec hP0
      i.val i.isLt
  by_cases hd1 : P.natDegree ≤ 1
  · rw [neffPaddedChildren_of_le_one hd1]
    refine ⟨rec, neffOneRecord, hrec, neffOneRecord_node h0, fun i => (hdisp i).trans ?_⟩
    refine (nodeArm_contents select factor q P.natDegree r c m _ _ _ i).trans ?_
    rw [ite_eq_left hd1]
    exact smallBranch_contents q _ i
  · have hd2 : 2 ≤ P.natDegree := by omega
    rw [neffPaddedChildren_of_two_le hd2]
    obtain ⟨left, right, hl, hr, hc⟩ := splitArm_node hTs hFs b hbr hbc hbm hg hv hrec hd2 hqD h0
      hbw (hcb _ hdD) (hchb _ hdD) (hT _ hdD) (hF _ hdD) (fun k side hk => hWf _ k side hk)
      (fun k side hk => hDf _ k side hk)
    refine ⟨left, right, hl, hr, fun i => (hdisp i).trans ?_⟩
    refine (nodeArm_contents select factor q P.natDegree r c m _ _ _ i).trans ?_
    rw [ite_eq_right hd1]
    exact hc i

end RelativizedClasses
