import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.PairQuery

/-! # The compressed parent reads the given moments and the two tensor payloads -/

namespace RelativizedClasses

/-- The exact compression input given by the pair moment and tensor computations. -/
def signMergePairCompressionBits (L : SignMergePairLayout) (M : LayerSchedule) (route : ℕ →
    AddressedGate)
    (input : Fin L.seed.literalCount → Bool) : Fin L.compression.literalCount → Bool :=
  signTableCompressionInputs
    (fun i => signMergePairMomentRead L M route input i.val)
    (fun (i : Fin (2 ^ L.q * L.parentPatternBits)) =>
      if i.val < L.patternTensor.resultCount then signMergePairPatternRead L input i.val else false)
    (fun (i : Fin (2 ^ L.q * L.parentQueryBits)) =>
      if i.val < L.queryTensor.resultCount then signMergePairQueryRead L input i.val else false)

private theorem signMergePairQueryFrame_moment (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) (input : Fin L.seed.literalCount → Bool) (hM : L.momentWidth
      ≤ M.width)
    (j : ℕ) (hj : j < L.momentWidth) :
    let mid := signMergePairQueryFrame L M route
    mid.contents input mid.depth (L.queryTensor.width + j) = signMergePairMomentRead L M route
      input j := by
  intro mid
  let i : Fin (L.momentWidth + L.patternTensor.resultCount) := ⟨j, hj.trans_le
    (Nat.le_add_right _ _)⟩
  rw [signMergePairQueryFrame_contents L M route input hM]
  have he := L.queryTensor.carryAlong_retained (signMergePairQueryBits L input)
    (signMergePairQuerySaved L M route input) le_rfl i
  refine he.trans ?_
  exact ite_eq_left hj

private theorem signMergePairQueryFrame_pattern (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) (input : Fin L.seed.literalCount → Bool) (hM : L.momentWidth
      ≤ M.width)
    (j : ℕ) (hj : j < L.patternTensor.resultCount) :
    let mid := signMergePairQueryFrame L M route
    mid.contents input mid.depth (L.queryTensor.width + L.momentWidth + j) =
      signMergePairPatternRead L input j := by
  intro mid
  let i : Fin (L.momentWidth + L.patternTensor.resultCount) := ⟨L.momentWidth + j,
    Nat.add_lt_add_left hj _⟩
  rw [signMergePairQueryFrame_contents L M route input hM,
    show L.queryTensor.width + L.momentWidth + j = L.queryTensor.width + i.val by
      change L.queryTensor.width + L.momentWidth + j = L.queryTensor.width + (L.momentWidth + j)
      exact Nat.add_assoc _ _ _]
  have he := L.queryTensor.carryAlong_retained (signMergePairQueryBits L input)
    (signMergePairQuerySaved L M route input) le_rfl i
  refine he.trans ?_
  have hn : ¬ L.momentWidth + j < L.momentWidth := by omega
  simp only [signMergePairQuerySaved, i, ite_eq_right hn, Nat.add_sub_cancel_left]

/-- Every literal of the compression circuit is the specified read of the moment
producer, a tensor payload, or a padding zero. -/
theorem signMergePairCompressed_contents (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) (input : Fin L.seed.literalCount → Bool) (hM : L.momentWidth
      ≤ M.width) :
    let S := signMergePairCompressed L M route
    S.contents input S.depth = L.compression.contents (signMergePairCompressionBits L M route input)
      L.compression.depth := by
  intro S
  let Q := signMergePairQueryFrame L M route
  let W := L.momentWidth
  let mid := W + 2 ^ L.q * L.parentPatternBits
  have hArgs : (fun i : Fin L.compression.literalCount =>
      (signMergePairCompressionRoute L i.val).eval (Q.contents input Q.depth)) =
      signMergePairCompressionBits L M route input := by
    funext i
    by_cases hW : i.val < W
    · have hMid : i.val < mid := hW.trans_le (Nat.le_add_right _ _)
      rw [signMergePairCompressionRoute, ite_eq_left hW, AddressedGate.eval,
        signMergePairCompressionBits, signTableCompressionInputs, dite_eq_left hMid,
        flaggedPayloadInputs, dite_eq_left hW]
      exact signMergePairQueryFrame_moment L M route input hM _ hW
    · rw [signMergePairCompressionRoute, ite_eq_right hW]
      by_cases hMid : i.val < mid
      · rw [ite_eq_left hMid, signMergePairCompressionBits, signTableCompressionInputs,
        dite_eq_left hMid,
          flaggedPayloadInputs, dite_eq_right hW]
        by_cases hp : i.val - W < L.patternTensor.resultCount
        · rw [ite_eq_left hp, ite_eq_left hp, AddressedGate.eval]
          exact signMergePairQueryFrame_pattern L M route input hM _ hp
        · rw [ite_eq_right hp, ite_eq_right hp, AddressedGate.eval]
      · rw [ite_eq_right hMid, signMergePairCompressionBits, signTableCompressionInputs,
        dite_eq_right hMid]
        by_cases hq : i.val - mid < L.queryTensor.resultCount
        · rw [ite_eq_left hq, ite_eq_left hq, AddressedGate.eval,
            signMergePairQueryFrame_contents L M route input hM]
          exact L.queryTensor.carryAlong_core _ _ (hq.trans_le L.queryTensor.resultCount_le)
        · rw [ite_eq_right hq, ite_eq_right hq, AddressedGate.eval]
  rw [LayerSchedule.routeInto_contents, hArgs]

/-- The pattern row output of one physical pair is the corresponding compression result. -/
theorem signMergePairSchedule_pattern (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) (input : Fin L.seed.literalCount → Bool) (hM : L.momentWidth
      ≤ M.width)
    (hSlots : L.slots ≤ 2 ^ L.q) (row : Fin L.slots) (bit : Fin L.parentPatternBits) :
    let S := signMergePairSchedule L M route
    let i : Fin (L.slots * L.parentPatternBits) := ⟨row.val * L.parentPatternBits + bit.val,
      block_address_lt row bit⟩
    let j : Fin (2 ^ L.q * L.parentPatternBits) :=
      i.castLE (Nat.mul_le_mul_right _ hSlots)
    S.circuit.eval input ⟨i.val, i.isLt.trans_le (Nat.le_add_right _ _)⟩ =
      L.compression.circuit.eval (signMergePairCompressionBits L M route input)
        ⟨j.val, j.isLt.trans_le (Nat.le_add_right _ _)⟩ := by
  intro S i j
  dsimp only [S, signMergePairSchedule]
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    signMergePairCollect, ite_eq_left i.isLt, AddressedGate.eval,
    signMergePairCompressed_contents L M route input hM, LayerSchedule.eval_eq_contents]
  rfl

/-- The query row output reads the query bank at its full-width source offset. -/
theorem signMergePairSchedule_query (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) (input : Fin L.seed.literalCount → Bool) (hM : L.momentWidth
      ≤ M.width)
    (hSlots : L.slots ≤ 2 ^ L.q) (row : Fin L.slots) (bit : Fin L.parentQueryBits) :
    let S := signMergePairSchedule L M route
    let i : Fin (L.slots * L.parentQueryBits) := ⟨row.val * L.parentQueryBits + bit.val,
      block_address_lt row bit⟩
    let j : Fin (2 ^ L.q * L.parentQueryBits) :=
      i.castLE (Nat.mul_le_mul_right _ hSlots)
    S.circuit.eval input ⟨L.slots * L.parentPatternBits + i.val, Nat.add_lt_add_left i.isLt _⟩ =
      L.compression.circuit.eval (signMergePairCompressionBits L M route input)
        ⟨2 ^ L.q * L.parentPatternBits + j.val, Nat.add_lt_add_left j.isLt _⟩ := by
  intro S i j
  have hi : ¬ L.slots * L.parentPatternBits + i.val < L.slots * L.parentPatternBits := by omega
  dsimp only [S, signMergePairSchedule]
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    signMergePairCollect, ite_eq_right hi, Nat.add_sub_cancel_left, AddressedGate.eval,
    signMergePairCompressed_contents L M route input hM, LayerSchedule.eval_eq_contents]
  rfl

end RelativizedClasses
