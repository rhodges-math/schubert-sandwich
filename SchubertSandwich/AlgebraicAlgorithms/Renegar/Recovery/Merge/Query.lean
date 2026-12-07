import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Matrix

/-! # Candidate queries, matrix words, and the common bank share one frame -/

namespace RelativizedClasses

/-- A retained register of the tensor query frame equals the designated route evaluated on the
tensor matrix frame. -/
theorem recoveryTensorQueryFrame_carry (L : SignMergePairLayout) (k : ℕ)
    (input : Fin L.seed.literalCount → Bool) (j : Fin (matrixBitWidth L.q + L.seed.width + 1)) :
    let T := recoveryTensorMatrixFrame L k
    let F := recoveryTensorQueryFrame L k
    F.contents input F.depth (L.queryTensor.width + j.val) =
      (recoveryTensorQueryCarry L j.val).eval (T.contents input T.depth) := by
  intro T F
  let Q := L.queryTensor
  let W := (signTensorWordMatrix L.q L.slots L.slots).width
  have h := LayerSchedule.routeCarryAlong_contents T Q (matrixBitWidth L.q + L.seed.width + 1)
    (signMergePairSlices (W + L.patternWidth) L.childWidth L.queryWidth) (recoveryTensorQueryCarry
      L) input
  exact (congrFun h _).trans (Q.carryAlong_retained _ _ le_rfl j)

/-- The original child-table registers are copied after the tensor matrix in the retained frame. -/
theorem recoveryTensorQueryFrame_retained (L : SignMergePairLayout) (k : ℕ)
    (input : Fin L.seed.literalCount → Bool) (i : Fin L.seed.width) :
    let F := recoveryTensorQueryFrame L k
    F.contents input F.depth (L.queryTensor.width + (matrixBitWidth L.q + i.val)) =
      L.seed.contents input L.seed.depth i.val := by
  intro F
  let W := matrixBitWidth L.q
  let j : Fin (W + L.seed.width + 1) := ⟨W + i.val, by have := i.isLt; omega⟩
  have h := recoveryTensorQueryFrame_carry L k input j
  change F.contents input F.depth (L.queryTensor.width + (W + i.val)) = _ at h
  rw [h, recoveryTensorQueryCarry, ite_eq_right (show ¬ W + i.val < W by omega),
    ite_eq_left (Nat.add_lt_add_left i.isLt W), Nat.add_sub_cancel_left, AddressedGate.eval]
  exact recoveryTensorMatrixFrame_retained L k input i

/-- The retained matrix section reads the packed tensor matrix registers unchanged. -/
theorem recoveryTensorQueryFrame_matrix (L : SignMergePairLayout) (k : ℕ)
    (input : Fin L.seed.literalCount → Bool) (i : Fin (matrixBitWidth L.q)) :
    let T := recoveryTensorMatrixFrame L k
    let F := recoveryTensorQueryFrame L k
    F.contents input F.depth (L.queryTensor.width + i.val) = T.contents input T.depth i.val := by
  intro T F
  let j : Fin (matrixBitWidth L.q + L.seed.width + 1) :=
    ⟨i.val, i.isLt.trans_le (le_trans (Nat.le_add_right _ _) (Nat.le_succ _))⟩
  have h := recoveryTensorQueryFrame_carry L k input j
  refine h.trans ?_
  simp only [recoveryTensorQueryCarry, j, i.isLt, ite_true, AddressedGate.eval]
  rfl

/-- The sentinel after the retained tensor matrix and child input is false. -/
theorem recoveryTensorQueryFrame_sentinel (L : SignMergePairLayout) (k : ℕ)
    (input : Fin L.seed.literalCount → Bool) :
    let F := recoveryTensorQueryFrame L k
    F.contents input F.depth (L.queryTensor.width + (matrixBitWidth L.q + L.seed.width))
      = false := by
  intro F
  let j : Fin (matrixBitWidth L.q + L.seed.width + 1) := ⟨_, Nat.lt_succ_self _⟩
  have h := recoveryTensorQueryFrame_carry L k input j
  refine h.trans ?_
  change (recoveryTensorQueryCarry L (matrixBitWidth L.q + L.seed.width)).eval _ = false
  rw [recoveryTensorQueryCarry, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
    ite_eq_right (Nat.lt_irrefl _), AddressedGate.eval]

/-- The tensor query frame prefix agrees with the paired query readback on the original input. -/
theorem recoveryTensorQueryFrame_query (L : SignMergePairLayout) (k : ℕ)
    (input : Fin L.seed.literalCount → Bool) (i : Fin L.queryTensor.resultCount) :
    let F := recoveryTensorQueryFrame L k
    F.contents input F.depth i.val = signMergePairQueryRead L input i.val := by
  intro F
  let Q := L.queryTensor
  let T := recoveryTensorMatrixFrame L k
  let W := (signTensorWordMatrix L.q L.slots L.slots).width
  let QRoute := signMergePairSlices (W + L.patternWidth) L.childWidth L.queryWidth
  let args : Fin Q.literalCount → Bool := fun j => (QRoute j.val).eval (T.contents input T.depth)
  have hKeep (j : ℕ) (hj : j < L.seed.width) : T.contents input T.depth (W + j) = L.seed.contents
    input 0 j :=
    recoveryTensorMatrixFrame_retained L k input ⟨j, hj⟩
  have hArgs : args = signMergePairQueryBits L input := by
    funext j
    have hj := j.isLt
    change j.val < L.queryWidth + L.queryWidth at hj
    change (QRoute j.val).eval _ = _
    unfold QRoute signMergePairQueryBits signMergePairSlices
    by_cases h : j.val < L.queryWidth
    · rw [ite_eq_left h, ite_eq_left h, AddressedGate.eval, AddressedGate.eval, Nat.add_assoc]
      apply hKeep
      change L.patternWidth + j.val < 2 * L.childWidth + L.auxBits
      rw [Nat.two_mul]
      have hc : L.childWidth = L.patternWidth + L.queryWidth := rfl
      omega
    · rw [ite_eq_right h, ite_eq_right h, AddressedGate.eval, AddressedGate.eval, Nat.add_assoc W,
      Nat.add_assoc W]
      apply hKeep
      change L.patternWidth + L.childWidth + (j.val - L.queryWidth) < 2 * L.childWidth + L.auxBits
      rw [Nat.two_mul]
      have hc : L.childWidth = L.patternWidth + L.queryWidth := rfl
      omega
  have h := LayerSchedule.routeCarryAlong_contents T Q (matrixBitWidth L.q + L.seed.width + 1)
    QRoute (recoveryTensorQueryCarry L) input
  have hr : F.contents input F.depth i.val = Q.contents args Q.depth i.val :=
    (congrFun h i.val).trans (Q.carryAlong_core _ _ (i.isLt.trans_le Q.resultCount_le))
  exact hr.trans (congrArg (fun v => Q.contents v Q.depth i.val) hArgs)

end RelativizedClasses
