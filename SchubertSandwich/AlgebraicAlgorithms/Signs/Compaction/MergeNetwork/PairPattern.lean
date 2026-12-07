import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.Pair

/-! # Preserve the child data while forming tensor patterns and moments -/

namespace RelativizedClasses

/-- The given moment routine uses just its routed literals from the complete pair frame. -/
def signMergePairMomentBits (L : SignMergePairLayout) (M : LayerSchedule) (route : ℕ →
    AddressedGate)
    (input : Fin L.seed.literalCount → Bool) (i : Fin M.literalCount) : Bool :=
  (route i.val).eval (L.seed.contents input 0)

/-- Read the given moment schedule on the literals routed from the complete pair seed. -/
def signMergePairMomentRead (L : SignMergePairLayout) (M : LayerSchedule) (route : ℕ →
    AddressedGate)
    (input : Fin L.seed.literalCount → Bool) : ℕ → Bool :=
  M.contents (signMergePairMomentBits L M route input) M.depth

/-- Read the two child pattern slices at their packet offsets. -/
def signMergePairPatternBits (L : SignMergePairLayout) (input : Fin L.seed.literalCount → Bool)
    (i : Fin L.patternTensor.literalCount) : Bool :=
  (signMergePairSlices 0 L.childWidth L.patternWidth i.val).eval (L.seed.contents input 0)

/-- Read the final registers of the tensor pattern schedule on the two child slices. -/
def signMergePairPatternRead (L : SignMergePairLayout) (input : Fin L.seed.literalCount → Bool) :
    ℕ → Bool :=
  L.patternTensor.contents (signMergePairPatternBits L input) L.patternTensor.depth

/-- The routed pattern input packs the left slice at zero and the right slice at the start of the
second child packet. -/
theorem signMergePairPatternInput_eq (L : SignMergePairLayout) (input : Fin L.seed.literalCount
    → Bool) :
    signMergePairPatternBits L input =
      signTensorPayloadInputs (left := L.slots) (right := L.slots)
        (L := L.patternBits) (R := L.patternBits)
        (fun i => L.seed.contents input 0 i.val)
        (fun i => L.seed.contents input 0 (L.childWidth + i.val)) := by
  funext i
  unfold signMergePairPatternBits signMergePairSlices signTensorPayloadInputs
  by_cases hi : i.val < L.patternWidth
  · rw [ite_eq_left hi, dite_eq_left hi, AddressedGate.eval, Nat.zero_add]
  · rw [ite_eq_right hi, dite_eq_right hi, AddressedGate.eval, Nat.zero_add]

private theorem signMergePairMomentFrame_contents (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) (input : Fin L.seed.literalCount → Bool) :
    let mid := signMergePairMomentFrame L M route
    let saved (i : Fin (2 * L.childWidth)) := L.seed.contents input 0 i.val
    mid.contents input mid.depth =
      (M.carryAlong (2 * L.childWidth)).contents
        (M.carryInputs (signMergePairMomentBits L M route input) saved) M.depth := by
  intro mid saved
  exact LayerSchedule.routeCarryAlong_contents L.seed M (2 * L.childWidth) route AddressedGate.copy
    input

/-- After the moment stage, the two original child packets remain at offset `M.width`. -/
theorem signMergePairMomentFrame_child (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) (input : Fin L.seed.literalCount → Bool) (j : ℕ) (hj : j < 2
      * L.childWidth) :
    let mid := signMergePairMomentFrame L M route
    mid.contents input mid.depth (M.width + j) = L.seed.contents input 0 j := by
  intro mid
  rw [signMergePairMomentFrame_contents]
  exact M.carryAlong_retained _ _ le_rfl ⟨j, hj⟩

/-- The first `M.width` registers after the moment stage agree with the given moment circuit. -/
theorem signMergePairMomentFrame_moment (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) (input : Fin L.seed.literalCount → Bool) (j : ℕ)
      (hj : j < M.width) :
    let mid := signMergePairMomentFrame L M route
    mid.contents input mid.depth j = signMergePairMomentRead L M route input j := by
  intro mid
  rw [signMergePairMomentFrame_contents]
  exact M.carryAlong_core _ _ hj

/-- A carried pair yields the same two payload slices at its new base address. -/
theorem signMergePairSlices_retained (base stride offset slice k : ℕ)
    {current initial : ℕ → Bool} (hSlice : offset + slice ≤ stride) (hk : k < slice + slice)
    (hKeep : ∀ j < 2 * stride, current (base + j) = initial j) :
    (signMergePairSlices (base + offset) stride slice k).eval current =
      (signMergePairSlices offset stride slice k).eval initial := by
  unfold signMergePairSlices
  by_cases h : k < slice
  · rw [ite_eq_left h, ite_eq_left h, AddressedGate.eval, AddressedGate.eval, Nat.add_assoc]
    exact hKeep _ (by omega)
  · rw [ite_eq_right h, ite_eq_right h, AddressedGate.eval, AddressedGate.eval]
    rw [show base + offset + stride + (k - slice) = base + (offset + stride + (k - slice)) by omega]
    exact hKeep _ (by omega)

/-- Carry the Cramer matrix and moment words followed by the two original child packets during
pattern enumeration. -/
def signMergePairPatternSaved (L : SignMergePairLayout) (M : LayerSchedule) (route : ℕ →
    AddressedGate)
    (input : Fin L.seed.literalCount → Bool) (i : Fin (L.momentWidth + 2 * L.childWidth)) : Bool :=
  if i.val < L.momentWidth then signMergePairMomentRead L M route input i.val
  else L.seed.contents input 0 (i.val - L.momentWidth)

/-- The pattern tensor preserves both child tables and the exact moment bank. -/
theorem signMergePairPatternFrame_contents (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) (input : Fin L.seed.literalCount → Bool) (hM : L.momentWidth
      ≤ M.width) :
    let P := L.patternTensor
    let mid := signMergePairPatternFrame L M route
    mid.contents input mid.depth =
      (P.carryAlong (L.momentWidth + 2 * L.childWidth)).contents
        (P.carryInputs (signMergePairPatternBits L input) (signMergePairPatternSaved L M
          route input))
        P.depth := by
  intro P mid
  let S := signMergePairMomentFrame L M route
  have hArgs : (fun i : Fin P.literalCount =>
      (signMergePairSlices M.width L.childWidth L.patternWidth i.val).eval
        (S.contents input S.depth)) = signMergePairPatternBits L input := by
    funext i
    change (signMergePairSlices (M.width + 0) L.childWidth L.patternWidth i.val).eval
      (S.contents input S.depth) = _
    exact signMergePairSlices_retained M.width _ 0 _ _
      (by simpa only [Nat.zero_add] using Nat.le_add_right L.patternWidth L.queryWidth)
      i.isLt (signMergePairMomentFrame_child L M route input)
  have hSaved : (fun i : Fin (L.momentWidth + 2 * L.childWidth) =>
      (signMergePairMomentHold L M i.val).eval (S.contents input S.depth)) =
      signMergePairPatternSaved L M route input := by
    funext i
    by_cases hi : i.val < L.momentWidth
    · rw [signMergePairMomentHold, ite_eq_left hi, AddressedGate.eval, signMergePairPatternSaved,
      ite_eq_left hi]
      exact signMergePairMomentFrame_moment L M route input _ (hi.trans_le hM)
    · rw [signMergePairMomentHold, ite_eq_right hi, AddressedGate.eval, signMergePairPatternSaved,
      ite_eq_right hi]
      exact signMergePairMomentFrame_child L M route input _ (by have h := i.isLt; omega)
  rw [LayerSchedule.routeCarryAlong_contents, hArgs, hSaved]

end RelativizedClasses
