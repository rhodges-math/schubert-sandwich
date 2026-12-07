import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.Resources

/-! # The real split schedule from the node step

`neffRealSplitSchedule_of_nodeStep : NeffNodeStep → NeffRealSplitSchedule`. -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- **Tree layer.** A uniform node step gives the addressed real-root splitting stage. -/
theorem neffRealSplitSchedule_of_nodeStep (h : NeffNodeStep) : NeffRealSplitSchedule := by
  obtain ⟨wordExponent, child, hq, hc, hd, hstep⟩ := h
  let family := neffTreeFamily wordExponent child
  have hfam : LayerDirectory family := neffTreeFamily_directory hq hc
  have hdepth : UnaryFn (fun x => (family x).depth) := neffTreeFamily_depth_unary hq hd
  have hg : UnaryFn (fun x => wordExponent x + (family x).depth + ((family x).width).size) :=
    (hq.add hdepth).add hfam.width.size_unary
  obtain ⟨constant, power, hpos, hbound⟩ := treeShape_unary_bound hg
  refine ⟨wordExponent, family, constant, power, hq, hfam, hpos, fun s => ?_⟩
  have hs := hstep s
  dsimp only at hs ⊢
  obtain ⟨hLit, B, hres, hq0, hn, hin, hB, hnode⟩ := hs
  obtain ⟨hL, hcount, hsem⟩ := neffTreeSchedule_correct (child s.encode) (wordExponent s.encode) B s
    hLit hres hq0 hn hin hB hnode (treeDepthFn_encode s)
  have hb := hbound s
  refine ⟨hL, hcount, hn, hin.trans_lt hB, by omega, by omega, ?_, hsem⟩
  have hsize : ((family s.encode).width).size ≤ constant * s.parameterSize ^ power := by omega
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) hsize)

end RelativizedClasses
