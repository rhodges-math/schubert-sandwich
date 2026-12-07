import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Correct
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Family

/-! # The node step from the Tests and Factors layers

`neffNodeStep_of_tests_factors : NeffSelectionTests → NeffFactorStep → NeffNodeStep`.

Choices:
* word exponent `nodeQ K x = nodeExponent K (shapeSize x)`, `K = CT + CF + pT + pF + 1`, where
  `shapeSize` is the total bit size of the five shape fields (`UnaryFn`);
* record budget `bound = inputBits + 1 + CF * T ^ pF` and word bound `w = bound + CT * T ^ pT`,
  `T = D + r + c + m + inputBits + 2`;
* arm bounds `nodeWf/nodeDf` (factor arms) and `nodeWb/nodeDb` (node arms) from
  `layer_power_bound` over `pair x (index bits)`. -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- The word exponent of the node step. -/
def nodeQ (K : ℕ) (x : List Bool) : ℕ := nodeExponent K (shapeSize x)

/-- All five decoded shape fields are strictly below two to the shape size. -/
theorem shapeFields_lt (s : NeffRealSplitShape) :
    s.budget.initialDegree < 2 ^ shapeSize s.encode ∧ s.budget.radiusBits < 2 ^ shapeSize s.encode ∧
      s.budget.clearanceBits < 2 ^ shapeSize s.encode ∧
      s.budget.matchingBits < 2 ^ shapeSize s.encode ∧ s.inputBits < 2 ^ shapeSize s.encode := by
  obtain ⟨eD, er, ec, em, ei⟩ := shapeFields_encode s
  have key : ∀ n, n.size ≤ shapeSize s.encode → n < 2 ^ shapeSize s.encode := fun n h =>
    (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by norm_num) h)
  have hs : shapeSize s.encode = s.budget.initialDegree.size + s.budget.radiusBits.size +
      s.budget.clearanceBits.size + s.budget.matchingBits.size + s.inputBits.size := by
    unfold shapeSize
    rw [eD, er, ec, em, ei]
  refine ⟨key _ ?_, key _ ?_, key _ ?_, key _ ?_, key _ ?_⟩ <;> omega

/-- **The node step.** -/
theorem neffNodeStep_of_tests_factors (hT : NeffSelectionTests) (hF : NeffFactorStep) :
    NeffNodeStep := by
  obtain ⟨select, budgetT, centerBits, CT, pT, hSdir, hSdep, hbT, hcT, hTspec⟩ := hT
  obtain ⟨factor, budgetF, childBits, CF, pF, hFdir, hFdep, hbF, hcF, hFspec⟩ := hF
  have hSU : SelectUniform select := ⟨hSdir, hSdep⟩
  have hFU : FactorUniform factor := ⟨hFdir, hFdep⟩
  have hq : UnaryFn (nodeQ (CT + CF + pT + pF + 1)) := nodeExponent_unary shapeSize_unary
  obtain ⟨C0, k0, C1, k1, hfb⟩ :=
    factor_bounds hFU hq shapeR_directory shapeC_directory shapeM_directory
  obtain ⟨C, k, hnb⟩ := nodeArm_bounds hSU hFU hq shapeR_directory shapeC_directory
    shapeM_directory (fun x d j side hj => (hfb x d j side hj).2)
  refine ⟨nodeQ (CT + CF + pT + pF + 1), fun x => nodeChild select factor
      (nodeQ (CT + CF + pT + pF + 1) x) (shapeR x) (shapeC x) (shapeM x)
      (nodeWf (nodeQ (CT + CF + pT + pF + 1)) C0 k0 C1 k1 x)
      (nodeDf (nodeQ (CT + CF + pT + pF + 1)) C0 k0 C1 k1 x)
      (nodeWb (nodeQ (CT + CF + pT + pF + 1)) C k x) (nodeDb (nodeQ (CT + CF + pT + pF + 1)) C k x),
    hq, ?_, ?_, ?_⟩
  · exact nodeChild_directory hSU hFU hq shapeR_directory shapeC_directory shapeM_directory
      (fun hf hb => nodeWf_directory hq C0 k0 C1 k1 hf hb)
      (fun hf hb => DirectoryNat.ofUnary (nodeDf_unary hq C0 k0 C1 k1 hf hb))
      (nodeWb_directory hq C k) (DirectoryNat.ofUnary (nodeDb_unary hq C k))
  · exact nodeChild_depth_unary hq (nodeDb_unary hq C k) (fun x d hd => (hnb x d hd).2)
  · intro s
    obtain ⟨eD, er, ec, em, ei⟩ := shapeFields_encode s
    have hlt := shapeFields_lt s
    obtain ⟨hqD, hBq, hX⟩ := nodeExponent_bounds (K := CT + CF + pT + pF + 1) (CT := CT) (pT := pT)
      (CF := CF) (pF := pF) le_rfl hlt.1 hlt.2.1 hlt.2.2.1 hlt.2.2.2.1 hlt.2.2.2.2
    have hqD' : s.budget.initialDegree < 2 ^ nodeQ (CT + CF + pT + pF + 1) s.encode := hqD
    refine ⟨rfl, s.inputBits + 1 + CF * (s.budget.initialDegree + s.budget.radiusBits +
        s.budget.clearanceBits + s.budget.matchingBits + s.inputBits + 2) ^ pF, rfl,
      by unfold nodeQ nodeExponent; omega, hqD', by omega, hBq, ?_⟩
    intro radius separation P rec hg hv hrec
    obtain ⟨left, right, hl, hr, hc⟩ := nodeChild_node
      (q := nodeQ (CT + CF + pT + pF + 1) s.encode) (r := shapeR s.encode) (c := shapeC s.encode)
      (m := shapeM s.encode)
      (w := s.inputBits + 1 + CF * (s.budget.initialDegree + s.budget.radiusBits +
        s.budget.clearanceBits + s.budget.matchingBits + s.inputBits + 2) ^ pF +
        CT * (s.budget.initialDegree + s.budget.radiusBits + s.budget.clearanceBits +
          s.budget.matchingBits + s.inputBits + 2) ^ pT)
      (fun d => hTspec _ d _ _) (fun d k side => hFspec _ d k _ _ _ side) s.budget er.symm ec.symm
      em.symm hqD' hBq (by omega) (Nat.le_add_right _ _)
      (fun d hd => by
        rw [er, ec]
        exact (hcT d _ _).trans ((pow_scale_le (by omega)).trans (Nat.le_add_left _ _)))
      (fun d hd => by
        rw [er, ec, em]
        exact (hcF d _ _ _).trans ((pow_scale_le (by omega)).trans (Nat.le_add_left _ _)))
      (fun d hd => by
        rw [er, ec]
        exact (hbT d _ _ _).trans_lt (hX _ (by omega)).1)
      (fun d hd => by
        rw [er, ec, em]
        exact (hbF d _ _ _ _).trans_lt (hX _ (by omega)).2)
      (fun d k side hk => (hfb _ d k side hk).1) (fun d k side hk => (hfb _ d k side hk).2)
      (fun d hd => (hnb _ d hd).1) (fun d hd => (hnb _ d hd).2) radius separation P rec hg hv hrec
    refine ⟨left, right, hl, hr, fun i => ?_⟩
    refine Eq.trans ?_ (hc i)
    exact congrArg (fun f => LayerSchedule.contents _ f _ i.val) (funext fun _ => rfl)

end RelativizedClasses
