import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.MatrixInput
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignTensor.Matrix

/-! # The padded matrix words and carried source have their advertised readout -/

namespace RelativizedClasses

open PolynomialSystems Matrix

/-- Each grid cell has the exact encoded character sign on active rows and columns and the identity
entry on padding. -/
theorem recoveryMatrixGrid_exact {n q k capacity : ℕ}
    (hCap : n ≤ capacity) (E : RecoveryMatrixFields) (S : LayerSchedule)
    (input : Fin S.literalCount → Bool)
    (p : Fin n → Fin (2 ^ k) → SignType) (e : Fin n → Fin (2 ^ k) → Fin 3)
    (hInput : RecoveryMatrixReads E capacity (S.contents input S.depth) p e)
    (row col : Fin (2 ^ q)) (b : Fin 2) :
    let C := recoveryEntrySchedule k
    let G := recoveryMatrixGrid S q k capacity E
    let a := recoveryPaddedPattern p col.val
    let d := recoveryPaddedPower e row.val
    G.contents input G.depth ((matrixCell row col).val * C.width + b.val) =
      sturmSignBit (if row.val < n ∧ col.val < n then ∏ j, a j ^ (d j).val
        else if row = col then 1 else 0) b := by
  intro C G a d
  let N := 2 ^ q
  let W := C.replicate (N * N)
  let cell := matrixCell row col
  let place (r c : Fin N) := recoveryEntryBits (recoveryPaddedPattern p c.val) (recoveryPaddedPower
    e r.val)
    (decide (c.val < n)) (decide (r.val < n)) (decide (r = c))
  let source := fun i : Fin (N * N) =>
    let key := (signTensorPairEquiv N N) i
    place key.1 key.2
  let args : Fin W.literalCount → Bool := fun i =>
    (recoveryMatrixArgument q k capacity E i.val).eval (S.contents input S.depth)
  have hArgs : args = C.packBlocks source := by
    funext i
    obtain ⟨j, b, hWire⟩ := exists_block_address i
    obtain ⟨r, c, hCell⟩ := exists_block_address (show Fin (N * N) from j)
    have hj : j = matrixCell r c := Fin.ext hCell
    have hi : i = ⟨j.val * C.width + b.val, block_address_lt j b⟩ := Fin.ext hWire
    have hPair : (signTensorPairEquiv N N) (matrixCell r c) = (r, c) :=
      signTensorPair_index r c
    rw [hi, C.packBlocks_at, hj]
    have hExact := recoveryMatrixArgument_exact hCap E (S.contents input S.depth) p e hInput r c b
    simpa only [args, source, hPair, place] using hExact
  let reg : Fin C.width := ⟨b.val, b.isLt.trans_le C.resultCount_le⟩
  have hAddr : cell.val * C.width + reg.val < W.width := block_address_lt cell reg
  have hCarry := LayerSchedule.routeCarryAlong_contents S W S.width
    (recoveryMatrixArgument q k capacity E) AddressedGate.copy input
  change G.contents input G.depth = (W.carryAlong S.width).contents
    (W.carryInputs args (fun j => S.contents input S.depth j.val)) W.depth at hCarry
  rw [hCarry, W.carryAlong_core _ _ hAddr, hArgs, C.replicate_contents source C.depth cell reg,
    ← C.eval_eq_contents _ b]
  have hPair : (signTensorPairEquiv N N) cell = (row, col) := signTensorPair_index row col
  change C.circuit.eval (place ((signTensorPairEquiv N N) cell).1 ((signTensorPairEquiv N N)
    cell).2) b = _
  rw [hPair]
  unfold place
  rw [recoveryEntrySchedule_eval]
  by_cases hr : row.val < n <;> by_cases hc : col.val < n <;> simp [hr, hc]
  rfl

/-- The packed recovery matrix frame keeps the source registers unchanged after the matrix
prefix. -/
theorem recoveryMatrixFrame_retained {S : LayerSchedule} {q k capacity : ℕ}
    (E : RecoveryMatrixFields) (input : Fin S.literalCount → Bool) (i : Fin S.width) :
    let T := recoveryMatrixFrame S q k capacity E
    T.contents input T.depth (matrixBitWidth q + i.val) = S.contents input S.depth i.val := by
  intro T
  let C := recoveryEntrySchedule k
  let W := C.replicate (2 ^ q * 2 ^ q)
  let G := recoveryMatrixGrid S q k capacity E
  let H := recoveryMatrixSignGrid S q k capacity E
  let size := matrixBitWidth q
  rw [LayerSchedule.routeInto_contents]
  let j : Fin (size + S.width) := ⟨size + i.val, Nat.add_lt_add_left i.isLt _⟩
  rw [bitSource_contents (i := j)]
  change (recoveryMatrixCollect q k (size + i.val)).eval (H.contents input H.depth) = _
  rw [recoveryMatrixCollect, ite_eq_right (by omega), Nat.add_sub_cancel_left, AddressedGate.eval]
  have hPos : W.width + i.val < W.width + S.width := Nat.add_lt_add_left i.isLt _
  have hH := congrFun (G.routeInto_contents (bitSource (W.width + S.width))
    (recoveryMatrixNegateRoute k W.width) input) (W.width + i.val)
  change H.contents input H.depth (W.width + i.val) = _ at hH
  have hKeep : ¬ (W.width + i.val < W.width ∧ (W.width + i.val) % C.width = 2) := by omega
  rw [hH, bitSource_contents (i := ⟨W.width + i.val, hPos⟩), recoveryMatrixNegateRoute,
    ite_eq_right hKeep, AddressedGate.eval]
  exact (congrFun (LayerSchedule.routeCarryAlong_contents S W S.width
    (recoveryMatrixArgument q k capacity E) AddressedGate.copy input) _).trans
    (W.carryAlong_retained _ _ le_rfl i)

/-- The matrix prefix encodes the integer ternary character matrix with its identity padding. -/
theorem recoveryMatrixFrame_matrix {n q k capacity : ℕ}
    (hCap : n ≤ capacity) (hFit : capacity ≤ 2 ^ q) (E : RecoveryMatrixFields) (S : LayerSchedule)
    (input : Fin S.literalCount → Bool)
    (p : Fin n → Fin (2 ^ k) → SignType) (e : Fin n → Fin (2 ^ k) → Fin 3)
    (hInput : RecoveryMatrixReads E capacity (S.contents input S.depth) p e)
    (i : Fin (matrixBitWidth q)) :
    let T := recoveryMatrixFrame S q k capacity E
    T.contents input T.depth i.val = matrixWordBits (integerMatrixWord (hCap.trans hFit)
      (integerTernaryQueryMatrix e p)) i := by
  intro T
  let C := recoveryEntrySchedule k
  let W := C.replicate (2 ^ q * 2 ^ q)
  let G := recoveryMatrixGrid S q k capacity E
  let H := recoveryMatrixSignGrid S q k capacity E
  obtain ⟨cell, bit, he⟩ := exists_block_address i
  obtain ⟨row, col, hc⟩ := exists_block_address (show Fin (2 ^ q * 2 ^ q) from cell)
  have hCell : cell = matrixCell row col := Fin.ext hc
  have hi : i = matrixTerm row col bit := Fin.ext (he.trans (congrArg (fun j : Fin
    (2 ^ q * 2 ^ q) =>
    j.val * 2 ^ q + bit.val) hCell))
  let a := recoveryPaddedPattern p col.val
  let d := recoveryPaddedPower e row.val
  let s : SignType := if row.val < n ∧ col.val < n then ∏ j, a j ^ (d j).val
    else if row = col then 1 else 0
  have hEntry : integerMatrixWord (hCap.trans hFit) (integerTernaryQueryMatrix e p) row col =
      (signedInteger s : ZMod (2 ^ (2 ^ q))) := by
    change ((PolynomialSystems.MatrixPadding.identityPad (hCap.trans hFit)
      (integerTernaryQueryMatrix e p)) row col : ZMod (2 ^ (2 ^ q))) = _
    unfold PolynomialSystems.MatrixPadding.identityPad
    by_cases hr : row.val < n <;> by_cases hcol : col.val < n
    · simp only [hr, hcol, dite_true, s, and_self, ite_true]
      rw [recoverySignToInt_prod]
      simp [a, d, recoveryPaddedPattern, hcol, recoveryPaddedPower, hr, integerTernaryQueryMatrix]
    · have hne : row ≠ col := fun h => hcol (h ▸ hr)
      simp [hr, hcol, s, hne, signedInteger]
    · have hne : row ≠ col := fun h => hr (h.symm ▸ hcol)
      simp [hr, hcol, s, hne, signedInteger]
    · by_cases he : row = col <;> simp [hr, hcol, s, he, signedInteger]
  have hH (j : Fin C.width) :
      H.contents input H.depth (cell.val * C.width + j.val) =
        (recoveryMatrixNegateRoute k W.width (cell.val * C.width + j.val)).eval (G.contents
          input G.depth) := by
    change (G.routeInto (bitSource (W.width + S.width)) (recoveryMatrixNegateRoute k
      W.width)).contents input H.depth _ = _
    rw [LayerSchedule.routeInto_contents]
    exact bitSource_contents _ ⟨_, (block_address_lt cell j).trans_le (Nat.le_add_right _ _)⟩
  have hC : 5 ≤ C.width := le_max_right _ _
  let j0 : Fin C.width := ⟨0, by omega⟩
  let j2 : Fin C.width := ⟨2, by omega⟩
  have h0 : H.contents input H.depth (cell.val * C.width) = sturmSignBit s 0 := by
    have h := hH j0
    change H.contents input H.depth (cell.val * C.width + 0) = _ at h
    rw [recoveryMatrixNegateRoute, block_address_mod cell j0,
      ite_eq_right (by simp), AddressedGate.eval] at h
    have hG : G.contents input G.depth (cell.val * C.width + j0.val) = sturmSignBit s 0 := by
      rw [hCell]
      exact recoveryMatrixGrid_exact hCap E S input p e hInput row col 0
    simpa only [Nat.add_zero] using h.trans hG
  have h2 : H.contents input H.depth (cell.val * C.width + 2) = !(sturmSignBit s 1) := by
    have h' := hH j2
    have hj : (cell.val * C.width + j2.val) % C.width = 2 := block_address_mod cell j2
    have hh : cell.val * C.width + 2 < W.width := block_address_lt cell j2
    rw [recoveryMatrixNegateRoute, hj, ite_eq_left ⟨hh, rfl⟩, AddressedGate.eval] at h'
    change H.contents input H.depth (cell.val * C.width + 2) = _ at h'
    rw [h', show cell.val * C.width + 2 - 1 = cell.val * C.width + 1 by omega, hCell]
    exact congrArg Bool.not (recoveryMatrixGrid_exact hCap E S input p e hInput row col 1)
  rw [LayerSchedule.routeInto_contents]
  let slot : Fin (matrixBitWidth q + S.width) := ⟨i.val, i.isLt.trans_le (Nat.le_add_right _ _)⟩
  rw [bitSource_contents (i := slot)]
  change (recoveryMatrixCollect q k i.val).eval (H.contents input H.depth) = _
  rw [recoveryMatrixCollect, ite_eq_left i.isLt, he, recoveryMatrixWordRoute,
    block_address_div cell bit, block_address_mod cell bit]
  rw [hi, matrixWordBits_term, hEntry, recoverySignWord_bit]
  by_cases hbit : bit.val = 0
  · rw [ite_eq_left hbit, ite_eq_left hbit, AddressedGate.eval, h0]
  · rw [ite_eq_right hbit, ite_eq_right hbit, AddressedGate.eval, h0, h2]

end RelativizedClasses
