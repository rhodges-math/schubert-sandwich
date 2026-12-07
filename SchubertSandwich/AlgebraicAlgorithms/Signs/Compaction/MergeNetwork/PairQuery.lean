import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.PairPattern

/-! # Preserve the moments and candidate patterns through the query tensor -/

namespace RelativizedClasses

/-- Read the two child query slices after their respective pattern tables. -/
def signMergePairQueryBits (L : SignMergePairLayout) (input : Fin L.seed.literalCount → Bool)
    (i : Fin L.queryTensor.literalCount) : Bool :=
  (signMergePairSlices L.patternWidth L.childWidth L.queryWidth i.val).eval (L.seed.contents
    input 0)

/-- Read the final registers of the tensor query schedule on the two child query slices. -/
def signMergePairQueryRead (L : SignMergePairLayout) (input : Fin L.seed.literalCount → Bool) :
    ℕ → Bool :=
  L.queryTensor.contents (signMergePairQueryBits L input) L.queryTensor.depth

/-- The routed query input packs the left and right query slices at their respective offsets after
the pattern tables. -/
theorem signMergePairQueryInput_eq (L : SignMergePairLayout) (input : Fin L.seed.literalCount
    → Bool) :
    signMergePairQueryBits L input =
      signTensorPayloadInputs (left := L.slots) (right := L.slots)
        (L := L.queryBits) (R := L.queryBits)
        (fun i => L.seed.contents input 0 (L.patternWidth + i.val))
        (fun i => L.seed.contents input 0 (L.patternWidth + L.childWidth + i.val)) := by
  funext i
  unfold signMergePairQueryBits signMergePairSlices signTensorPayloadInputs
  by_cases hi : i.val < L.queryWidth
  · rw [ite_eq_left hi, dite_eq_left hi, AddressedGate.eval]
  · rw [ite_eq_right hi, dite_eq_right hi, AddressedGate.eval]

private theorem signMergePairPatternFrame_child (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) (input : Fin L.seed.literalCount → Bool) (hM : L.momentWidth
      ≤ M.width)
    (j : ℕ) (hj : j < 2 * L.childWidth) :
    let mid := signMergePairPatternFrame L M route
    mid.contents input mid.depth (L.patternTensor.width + L.momentWidth + j) =
      L.seed.contents input 0 j := by
  intro mid
  let saved : Fin (L.momentWidth + 2 * L.childWidth) :=
    ⟨L.momentWidth + j, Nat.add_lt_add_left hj _⟩
  rw [signMergePairPatternFrame_contents L M route input hM,
    show L.patternTensor.width + L.momentWidth + j = L.patternTensor.width + saved.val by
      change L.patternTensor.width + L.momentWidth + j = L.patternTensor.width + (L.momentWidth + j)
      exact Nat.add_assoc _ _ _]
  have he := L.patternTensor.carryAlong_retained (signMergePairPatternBits L input)
    (signMergePairPatternSaved L M route input) le_rfl saved
  refine he.trans ?_
  have hn : ¬ L.momentWidth + j < L.momentWidth := by omega
  simp only [signMergePairPatternSaved, saved, ite_eq_right hn, Nat.add_sub_cancel_left]

/-- Carry the Cramer matrix and moment words followed by the prepared tensor pattern rows during
query enumeration. -/
def signMergePairQuerySaved (L : SignMergePairLayout) (M : LayerSchedule) (route : ℕ →
    AddressedGate)
    (input : Fin L.seed.literalCount → Bool) (i : Fin (L.momentWidth + L.patternTensor.resultCount))
      : Bool :=
  if i.val < L.momentWidth then signMergePairMomentRead L M route input i.val
  else signMergePairPatternRead L input (i.val - L.momentWidth)

/-- The query tensor carries the previous pattern results and the moment words. -/
theorem signMergePairQueryFrame_contents (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) (input : Fin L.seed.literalCount → Bool) (hM : L.momentWidth
      ≤ M.width) :
    let Q := L.queryTensor
    let mid := signMergePairQueryFrame L M route
    mid.contents input mid.depth =
      (Q.carryAlong (L.momentWidth + L.patternTensor.resultCount)).contents
        (Q.carryInputs (signMergePairQueryBits L input) (signMergePairQuerySaved L M route input))
        Q.depth := by
  intro Q mid
  let S := signMergePairPatternFrame L M route
  let P := L.patternTensor
  have hArgs : (fun i : Fin Q.literalCount =>
      (signMergePairSlices (P.width + L.momentWidth + L.patternWidth) L.childWidth L.queryWidth
        i.val).eval
        (S.contents input S.depth)) = signMergePairQueryBits L input := by
    funext i
    exact signMergePairSlices_retained (P.width + L.momentWidth) _ L.patternWidth _ _
      le_rfl i.isLt (signMergePairPatternFrame_child L M route input hM)
  have hSaved : (fun i : Fin (L.momentWidth + P.resultCount) =>
      (signMergePairPatternHold L i.val).eval (S.contents input S.depth)) =
      signMergePairQuerySaved L M route input := by
    funext i
    by_cases hi : i.val < L.momentWidth
    · rw [signMergePairPatternHold, ite_eq_left hi, AddressedGate.eval,
        signMergePairPatternFrame_contents L M route input hM]
      let j : Fin (L.momentWidth + 2 * L.childWidth) := ⟨i.val, hi.trans_le (Nat.le_add_right _ _)⟩
      have he := P.carryAlong_retained (signMergePairPatternBits L input)
        (signMergePairPatternSaved L M route input) le_rfl j
      refine he.trans ?_
      simp only [signMergePairPatternSaved, signMergePairQuerySaved, j, ite_eq_left hi]
    · rw [signMergePairPatternHold, ite_eq_right hi, AddressedGate.eval,
        signMergePairPatternFrame_contents L M route input hM, signMergePairQuerySaved,
          ite_eq_right hi]
      have hj : i.val - L.momentWidth < P.resultCount := by have h := i.isLt; omega
      exact P.carryAlong_core _ _ (hj.trans_le P.resultCount_le)
  rw [LayerSchedule.routeCarryAlong_contents, hArgs, hSaved]

end RelativizedClasses
