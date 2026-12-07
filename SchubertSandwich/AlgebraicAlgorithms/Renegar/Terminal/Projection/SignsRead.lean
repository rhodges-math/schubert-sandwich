import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Projection.SignsLayout
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Arms

/-! # Exact readback of projection signs -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private abbrev classifyProjection (source : LayerSchedule) (q tests offset sideBase extra : ℕ) :=
  let workers := (signedWordSignSchedule q).replicate tests
  source.routeInto (workers.carryAlong extra) (workers.carryRoute
    (qeFreeProjectionSignLoad q offset) (fun i => .copy (sideBase + i)))

private theorem qeFreeProjectionSignBank_readGather {source : LayerSchedule}
    {q tests offset sideBase extra : ℕ} (input : Fin source.literalCount → Bool)
    (j : Fin (1 + 2 * tests + extra)) :
    let S := qeFreeProjectionSignBank source q tests offset sideBase extra
    let C := classifyProjection source q tests offset sideBase extra
    S.contents input S.depth j.val =
      (qeFreeProjectionSignGather q tests j.val).eval (C.contents input C.depth) := by
  intro S C
  let T := bitSource (1 + 2 * tests + extra)
  let route := qeFreeProjectionSignGather q tests
  change (C.routeInto T route).contents input (C.routeInto T route).depth j.val = _
  rw [congrFun (C.routeInto_contents T route input) j.val, bitSource_contents _ j]

private theorem classifyProjection_packed {source : LayerSchedule} {q tests offset : ℕ}
    (input : Fin source.literalCount → Bool) (z : Fin tests → ℤ)
    (hSource : ∀ (i : Fin tests) (bit : Fin (2 ^ q)),
      source.contents input source.depth (offset + (i.val * (2 ^ q * 2 ^ q) + bit.val)) =
        modularBit (z i : Word q) bit) :
    let W := signedWordSignSchedule q
    (fun i : Fin (tests * W.width) =>
      (qeFreeProjectionSignLoad q offset i.val).eval (source.contents input source.depth)) =
      W.packBlocks (fun i => modularBit (z i : Word q)) := by
  intro W
  funext addr
  obtain ⟨i, k, hk⟩ := exists_block_address addr
  have hd : addr.val / W.width = i.val := hk ▸ block_address_div i k
  have hm : addr.val % W.width = k.val := hk ▸ block_address_mod i k
  change (if addr.val % W.width < 2 ^ q then
    AddressedGate.copy (offset + (addr.val / W.width * (2 ^ q * 2 ^ q) + addr.val % W.width))
    else .constant false).eval (source.contents input source.depth) = _
  simp only [LayerSchedule.packBlocks, hd, hm]
  change (if k.val < 2 ^ q then AddressedGate.copy (offset + (i.val * (2 ^ q * 2 ^ q) + k.val))
    else .constant false).eval (source.contents input source.depth) =
    (if h : k.val < 2 ^ q then modularBit (z i : Word q) ⟨k.val, h⟩ else false)
  by_cases hb : k.val < 2 ^ q
  · rw [ite_eq_left hb, dite_eq_left hb, AddressedGate.eval]
    exact hSource i ⟨k.val, hb⟩
  · rw [ite_eq_right hb, dite_eq_right hb, AddressedGate.eval]

private theorem classifyProjection_reads {source : LayerSchedule} {q tests offset sideBase
    extra : ℕ}
    (input : Fin source.literalCount → Bool) (z : Fin tests → ℤ)
    (hFit : ∀ i, signedWordFits (2 ^ q) (z i))
    (hSource : ∀ (i : Fin tests) (bit : Fin (2 ^ q)),
      source.contents input source.depth (offset + (i.val * (2 ^ q * 2 ^ q) + bit.val)) =
        modularBit (z i : Word q) bit)
    (i : Fin tests) (tag : Fin 2) :
    let C := classifyProjection source q tests offset sideBase extra
    C.contents input C.depth (i.val * (signedWordSignSchedule q).width + tag.val) =
      sturmSignBit (SignType.sign (z i)) tag := by
  intro C
  let W := signedWordSignSchedule q
  let B := W.replicate tests
  let k : Fin W.width := tag.castLE W.resultCount_le
  have haddr : i.val * W.width + tag.val < B.width := block_address_lt i k
  change (source.routeInto (B.carryAlong extra) _).contents input
    (source.routeInto (B.carryAlong extra) _).depth (i.val * W.width + tag.val) = _
  rw [LayerSchedule.routeCarryAlong_contents, classifyProjection_packed input z hSource,
    B.carryAlong_core _ _ haddr]
  have hBlock := W.replicate_contents (fun j => modularBit (z j : Word q)) W.depth i k
  change B.contents (W.packBlocks (fun j => modularBit (z j : Word q))) B.depth
      (i.val * W.width + tag.val) = W.contents (modularBit (z i : Word q)) W.depth tag.val at hBlock
  exact hBlock.trans ((W.eval_eq_contents (modularBit (z i : Word q)) tag).symm.trans
    (signedWordSignSchedule_eval (z i) (hFit i) tag))

/-- The leading register lane is precisely the canonical one-row sign profile. -/
theorem qeFreeProjectionSignBank_reads {source : LayerSchedule} {q tests offset sideBase extra : ℕ}
    (input : Fin source.literalCount → Bool) (z : Fin tests → ℤ)
    (hFit : ∀ i, signedWordFits (2 ^ q) (z i))
    (hSource : ∀ (i : Fin tests) (bit : Fin (2 ^ q)),
      source.contents input source.depth (offset + (i.val * (2 ^ q * 2 ^ q) + bit.val)) =
        modularBit (z i : Word q) bit)
    (j : Fin (1 + 2 * tests)) :
    let S := qeFreeProjectionSignBank source q tests offset sideBase extra
    S.contents input S.depth j.val = qeRetainedRowBits (fun i => SignType.sign (z i)) j := by
  intro S
  let C := classifyProjection source q tests offset sideBase extra
  have hGather := qeFreeProjectionSignBank_readGather (q := q) (tests := tests) (offset := offset)
    (sideBase := sideBase) (extra := extra) input (j.castLE (Nat.le_add_right _ _))
  change S.contents input S.depth j.val = (qeFreeProjectionSignGather q tests j.val).eval
    (C.contents input C.depth) at hGather
  rw [hGather]
  by_cases hz : j.val = 0
  · simp only [qeFreeProjectionSignGather, qeRetainedRowBits, hz, ite_true, AddressedGate.eval]
  have jpos : 0 < j.val := by omega
  let k : Fin (tests * 2) := ⟨j.val - 1, by have hj := j.isLt; omega⟩
  obtain ⟨i, tag, ht⟩ := exists_block_address k
  change j.val - 1 = i.val * 2 + tag.val at ht
  have hj : j.val = 1 + (2 * i.val + tag.val) := by omega
  have hd : (j.val - 1) / 2 = i.val := ht ▸ block_address_div i tag
  have hm : (j.val - 1) % 2 = tag.val := ht ▸ block_address_mod i tag
  have hfin : j = ⟨1 + (2 * i.val + tag.val), by
      have h := block_address_lt i tag
      omega⟩ := Fin.ext hj
  have htag := qeRetainedRowBits_tag (fun i => SignType.sign (z i)) i tag
  rw [← hfin] at htag
  rw [htag]
  simp only [qeFreeProjectionSignGather, ite_eq_right hz, ite_eq_left j.isLt, hd, hm]
  by_cases htag0 : tag.val = 0
  · rw [ite_eq_left htag0, ite_eq_left htag0, AddressedGate.eval]
    have h := classifyProjection_reads (sideBase := sideBase) (extra := extra)
      input z hFit hSource i (1 : Fin 2)
    change C.contents input C.depth (i.val * (signedWordSignSchedule q).width + 1) =
      sturmSignBit (SignType.sign (z i)) (1 : Fin 2) at h
    rw [h]
    cases SignType.sign (z i) <;> decide
  · rw [ite_eq_right htag0, ite_eq_right htag0, AddressedGate.eval]
    have h := classifyProjection_reads (sideBase := sideBase) (extra := extra)
      input z hFit hSource i (0 : Fin 2)
    change C.contents input C.depth (i.val * (signedWordSignSchedule q).width) =
      sturmSignBit (SignType.sign (z i)) (0 : Fin 2) at h
    rw [h]
    cases SignType.sign (z i) <;> decide

/-- The optional suffix is preserved separately from the sign profile. -/
theorem qeFreeProjectionSignBank_saved {source : LayerSchedule} {q tests offset sideBase extra : ℕ}
    (input : Fin source.literalCount → Bool) (i : Fin extra) :
    let S := qeFreeProjectionSignBank source q tests offset sideBase extra
    S.contents input S.depth (1 + 2 * tests + i.val) =
      source.contents input source.depth (sideBase + i.val) := by
  intro S
  let b := 1 + 2 * tests
  let j : Fin (b + extra) := ⟨b + i.val, Nat.add_lt_add_left i.isLt _⟩
  change S.contents input S.depth j.val = _
  rw [qeFreeProjectionSignBank_readGather (q := q) (tests := tests) (offset := offset)
    (sideBase := sideBase) (extra := extra) input j]
  change (qeFreeProjectionSignGather q tests (b + i.val)).eval _ = _
  have h0 : ¬ b + i.val = 0 := by dsimp [b]; omega
  have hlt : ¬ b + i.val < 1 + 2 * tests := by dsimp [b]; omega
  simp only [qeFreeProjectionSignGather, ite_eq_right h0, ite_eq_right hlt, AddressedGate.eval]
  change (classifyProjection source q tests offset sideBase extra).contents input _
    (tests * (signedWordSignSchedule q).width + (b + i.val - b)) = _
  rw [Nat.add_sub_cancel_left]
  unfold classifyProjection
  rw [LayerSchedule.routeCarryAlong_contents]
  exact ((signedWordSignSchedule q).replicate tests).carryAlong_retained _ _ le_rfl i

end RelativizedClasses
