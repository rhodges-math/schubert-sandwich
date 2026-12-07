import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Packed
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignCramerPadding

/-! # The tensor matrix uses only the two child sign tables -/

namespace RelativizedClasses

open PolynomialSystems Matrix

/-- Copying the source frame to a new offset preserves the child-packet readback at the shifted
start. -/
theorem RecoveryChildPacked.retained {n k cap start : ℕ} {S : LayerSchedule}
    (input : Fin S.literalCount → Bool) (p : Fin n → Fin k → SignType) (e : Fin n → Fin k → Fin 3)
    (hWidth : start + (cap * (k * 2 + 1) + cap * (k * 2 + 1)) ≤ S.width)
    (h : RecoveryChildPacked (S.contents input S.depth) start cap p e)
    (T : LayerSchedule) (offset : ℕ) (ht : T.literalCount = S.literalCount)
    (hRead : ∀ j : Fin S.width, T.contents (fun i => input (i.cast ht)) T.depth (offset + j.val) =
      S.contents input S.depth j.val) :
    RecoveryChildPacked (T.contents (fun i => input (i.cast ht)) T.depth) (offset + start)
      cap p e := by
  apply h.shift
  intro j
  let i : Fin S.width := ⟨start + j.val, (Nat.add_lt_add_left j.isLt start).trans_le hWidth⟩
  simpa only [i, Nat.add_assoc] using hRead i

/-- The original pair input stays available behind the tensor work region. -/
theorem recoveryTensorMatrixFrame_retained (L : SignMergePairLayout) (k : ℕ)
    (input : Fin L.seed.literalCount → Bool) (j : Fin L.seed.width) :
    let T := recoveryTensorMatrixFrame L k
    let K := signTensorWordMatrix L.q L.slots L.slots
    T.contents input T.depth (K.width + j.val) = L.seed.contents input L.seed.depth j.val := by
  intro T K
  let A := recoveryMatrixFrame L.seed L.q k L.slots (recoveryChildFields L 0)
  let B := recoveryChildMatrices L k
  let W := matrixBitWidth L.q
  let first := recoveryChildFields L 0
  let second := recoveryChildFields L (W + L.childWidth)
  let hRoute := LayerSchedule.routeCarryAlong_contents B K L.seed.width
    (recoveryTensorMatrixSwapGate L.q) (fun i => .copy (2 * W + i)) input
  let z := fun i : Fin L.seed.width => B.contents input B.depth (2 * W + i.val)
  have hRead : T.contents input T.depth (K.width + j.val) = z j :=
    (congrFun hRoute _).trans (K.carryAlong_retained _ _ le_rfl j)
  have hA : W + j.val < A.width :=
    (Nat.add_lt_add_left j.isLt W).trans_le A.resultCount_le
  refine hRead.trans ?_
  change B.contents input B.depth (2 * W + j.val) = _
  rw [Nat.two_mul, Nat.add_assoc]
  exact (recoveryMatrixFrame_retained (S := A) (q := L.q) (k := k) (capacity := L.slots) second
    input ⟨W + j.val, hA⟩).trans
    (recoveryMatrixFrame_retained (S := L.seed) (q := L.q) (k := k) (capacity := L.slots)
      first input j)

/-- The matrix prefix is exactly the packed integer tensor of the two child ternary query
matrices. -/
theorem recoveryTensorMatrixFrame_exact {l r : ℕ} (L : SignMergePairLayout) {k : ℕ}
    (hp : L.patternBits = 2 ^ k * 2) (he : L.queryBits = 2 ^ k * 2)
    (hl : l ≤ L.slots) (hr : r ≤ L.slots) (hPos : 0 < L.slots)
    (hFit : L.slots * L.slots ≤ 2 ^ L.q)
    (input : Fin L.seed.literalCount → Bool)
    (pL : Fin l → Fin (2 ^ k) → SignType) (eL : Fin l → Fin (2 ^ k) → Fin 3)
    (pR : Fin r → Fin (2 ^ k) → SignType) (eR : Fin r → Fin (2 ^ k) → Fin 3)
    (hLeft : RecoveryChildPacked (L.seed.contents input L.seed.depth) 0 L.slots pL eL)
    (hRight : RecoveryChildPacked (L.seed.contents input L.seed.depth) L.childWidth L.slots pR eR)
    (i : Fin (matrixBitWidth L.q)) :
    let T := recoveryTensorMatrixFrame L k
    T.contents input T.depth i.val = matrixWordBits (integerMatrixWord hFit
      (signTensorQueryMatrix hl hr (integerTernaryQueryMatrix eL pL) (integerTernaryQueryMatrix
        eR pR))) i := by
  intro T
  let W := matrixBitWidth L.q
  let J := integerTernaryQueryMatrix eL pL
  let K := integerTernaryQueryMatrix eR pR
  let C := signTensorWordMatrix L.q L.slots L.slots
  let first := recoveryChildFields L 0
  let second := recoveryChildFields L (W + L.childWidth)
  let A := recoveryMatrixFrame L.seed L.q k L.slots first
  let B := recoveryChildMatrices L k
  have hSlot : L.slots ≤ 2 ^ L.q :=
    (Nat.le_mul_of_pos_right L.slots hPos).trans hFit
  have hL : RecoveryMatrixReads first L.slots (L.seed.contents input L.seed.depth) pL eL :=
    hLeft.matrixInput L _ _ _ _ hp he
  have hWidth : L.childWidth + (L.slots * (2 ^ k * 2 + 1) + L.slots * (2 ^ k * 2 + 1)) ≤
      L.seed.width := by
    rw [show L.slots * (2 ^ k * 2 + 1) + L.slots * (2 ^ k * 2 + 1) = L.childWidth by
      simp only [SignMergePairLayout.childWidth, SignMergePairLayout.patternWidth,
        SignMergePairLayout.queryWidth, hp, he]]
    change L.childWidth + L.childWidth ≤ 2 * L.childWidth + L.auxBits
    omega
  have hR : RecoveryMatrixReads second L.slots (A.contents input A.depth) pR eR := by
    have hKeep := hRight.retained input _ _ hWidth A W rfl (recoveryMatrixFrame_retained (S :=
      L.seed) (q := L.q) (k := k) (capacity := L.slots) first input)
    exact hKeep.matrixInput L _ _ _ _ hp he
  have left (j : Fin W) : A.contents input A.depth j.val = matrixWordBits (integerMatrixWord
    (hl.trans hSlot) J) j :=
    recoveryMatrixFrame_matrix hl hSlot first L.seed input pL eL hL j
  have right (j : Fin W) : B.contents input B.depth j.val = matrixWordBits (integerMatrixWord
    (hr.trans hSlot) K) j :=
    recoveryMatrixFrame_matrix hr hSlot second A input pR eR hR j
  have leftAgain (j : Fin W) : B.contents input B.depth (W + j.val) =
      matrixWordBits (integerMatrixWord (hl.trans hSlot) J) j :=
    (recoveryMatrixFrame_retained (S := A) (q := L.q) (k := k) (capacity := L.slots) second
      input ⟨j.val,
      j.isLt.trans_le (le_trans (Nat.le_add_right _ _) A.resultCount_le)⟩).trans (left j)
  let args : Fin C.literalCount → Bool := fun j =>
    (recoveryTensorMatrixSwapGate L.q j.val).eval (B.contents input B.depth)
  have hArgs : args = carryInputs (matrixWordBits (integerMatrixWord (hl.trans hSlot) J))
      (matrixWordBits (integerMatrixWord (hr.trans hSlot) K)) := by
    funext j
    change (recoveryTensorMatrixSwapGate L.q j.val).eval _ = _
    unfold recoveryTensorMatrixSwapGate carryInputs
    by_cases hj : j.val < W
    · rw [ite_eq_left hj, dite_eq_left hj, AddressedGate.eval]
      exact leftAgain ⟨j.val, hj⟩
    · rw [ite_eq_right hj, dite_eq_right hj, AddressedGate.eval]
      exact right ⟨j.val - W, by have h := j.isLt; change j.val < 2 * W at h; omega⟩
  have hRoute := LayerSchedule.routeCarryAlong_contents B C L.seed.width
    (recoveryTensorMatrixSwapGate L.q) (fun j => .copy (2 * W + j)) input
  have hRead : T.contents input T.depth i.val = C.contents args C.depth i.val :=
    (congrFun hRoute i.val).trans (C.carryAlong_core _ _ (i.isLt.trans_le C.resultCount_le))
  rw [hRead, hArgs, ← C.eval_eq_contents _ i]
  simpa only [integerMatrixWord, PolynomialSystems.MatrixPadding.identityPad_identityPad] using
    signTensorWordMatrix_integer hl hr hSlot hSlot hPos hFit J K i

end RelativizedClasses
