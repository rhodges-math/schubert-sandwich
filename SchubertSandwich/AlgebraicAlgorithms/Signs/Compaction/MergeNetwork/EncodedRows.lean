import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.TensorEncoding

/-! # The prepared pair rows read the active child encodings -/

namespace RelativizedClasses

/-- For two active child pattern rows, the candidate pattern encodes their joined payload in
left-to-right order. -/
theorem signMergePairPatternRows_active {A I J : Type*} (L : SignMergePairLayout)
    (input : Fin L.seed.literalCount → Bool)
    (left : (I → A) → Fin L.patternBits → Bool) (right : (J → A) → Fin L.patternBits → Bool)
    (x : I → A) (y : J → A) (i : Fin (2 ^ L.q)) (hi : i.val < L.slots * L.slots)
    (bit : Fin L.parentPatternBits)
    (hl : ∀ b : Fin (L.patternBits + 1), L.seed.contents input 0
        ((signTensorPair (⟨i.val, hi⟩ : Fin (L.slots * L.slots))).1.val * (L.patternBits +
          1) + b.val) =
      signMergeActivePayload left x b)
    (hr : ∀ b : Fin (L.patternBits + 1), L.seed.contents input 0
        (L.childWidth + ((signTensorPair (⟨i.val, hi⟩ : Fin (L.slots * L.slots))).2.val *
          (L.patternBits + 1) + b.val)) = signMergeActivePayload right y b) :
    signMergePairPatternRows L input i bit = signMergeTensorEncoding left right (Sum.elim x
      y) bit := by
  let slot : Fin (L.slots * L.slots) := ⟨i.val, hi⟩
  let wire : Fin L.patternTensor.resultCount :=
    ⟨slot.val * L.parentPatternBits + bit.val, block_address_lt slot bit⟩
  rw [signMergePairPatternRows, ite_eq_left wire.isLt, signMergePairPatternRead,
    signMergePairPatternInput_eq]
  refine (LayerSchedule.eval_eq_contents _ _ wire).symm.trans ?_
  exact signTensorPayload_activeRow left right x y _ _ slot bit hl hr

/-- For two active child query rows, the candidate query encodes their joined payload in
left-to-right order. -/
theorem signMergePairQueryRows_active {A I J : Type*} (L : SignMergePairLayout)
    (input : Fin L.seed.literalCount → Bool)
    (left : (I → A) → Fin L.queryBits → Bool) (right : (J → A) → Fin L.queryBits → Bool)
    (x : I → A) (y : J → A) (i : Fin (2 ^ L.q)) (hi : i.val < L.slots * L.slots)
    (bit : Fin L.parentQueryBits)
    (hl : ∀ b : Fin (L.queryBits + 1), L.seed.contents input 0
        (L.patternWidth + ((signTensorPair (⟨i.val, hi⟩ : Fin (L.slots * L.slots))).1.val *
          (L.queryBits + 1) +
          b.val)) = signMergeActivePayload left x b)
    (hr : ∀ b : Fin (L.queryBits + 1), L.seed.contents input 0
        (L.patternWidth + L.childWidth + ((signTensorPair (⟨i.val, hi⟩ : Fin (L.slots *
          L.slots))).2.val *
          (L.queryBits + 1) + b.val)) = signMergeActivePayload right y b) :
    signMergePairQueryRows L input i bit = signMergeTensorEncoding left right (Sum.elim x
      y) bit := by
  let slot : Fin (L.slots * L.slots) := ⟨i.val, hi⟩
  let wire : Fin L.queryTensor.resultCount :=
    ⟨slot.val * L.parentQueryBits + bit.val, block_address_lt slot bit⟩
  rw [signMergePairQueryRows, ite_eq_left wire.isLt, signMergePairQueryRead,
    signMergePairQueryInput_eq]
  refine (LayerSchedule.eval_eq_contents _ _ wire).symm.trans ?_
  exact signTensorPayload_activeRow left right x y _ _ slot bit hl hr

end RelativizedClasses
