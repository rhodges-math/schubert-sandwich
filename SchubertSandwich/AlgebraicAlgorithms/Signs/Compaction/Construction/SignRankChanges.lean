import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignPrefixRankMasks
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignCramerFlags

/-! # Adjacent prefix masks select the independent query rows -/

namespace RelativizedClasses

open Complexity

/-- The first bank negates each prefix mask. The second bank reads the following prefix. -/
def signAdjacentMaskRoute (q wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let stride := (parallelDegreeMask q).width
  if wire < N * N then
    .neg (wire / N * stride + wire % N)
  else
    let k := wire - N * N
    .copy (((k / N + 1) % N) * stride + k % N)

/-- Pair each negated prefix rank mask with the mask for the following prefix. -/
abbrev signAdjacentMasks (q m : ℕ) : LayerSchedule :=
  (signPrefixRankMasks q m).routeInto (bitSource (2 * (2 ^ q * 2 ^ q)))
    (signAdjacentMaskRoute q)

/-- A bit is present when it belongs to the next rank but not the preceding rank. -/
def signRankMismatchRoute (q wire : ℕ) : AddressedGate :=
  .conj wire (2 ^ q * 2 ^ q + wire)

/-- Mark each bit set in the following prefix rank mask and cleared in the preceding mask. -/
abbrev signRankMismatchBits (q m : ℕ) : LayerSchedule :=
  (signAdjacentMasks q m).routeInto (bitSource (2 ^ q * 2 ^ q)) (signRankMismatchRoute q)

private abbrev signRankMismatchBank (q m : ℕ) : LayerSchedule :=
  (signRankMismatchBits q m).routeInto ((balancedDisjunction q).replicate (2 ^ q))
    (signBankPrefixRoute (2 ^ q) (balancedDisjunction q))

/-- Collect the flags of rows whose inclusion increases rank. -/
abbrev signRetainedRows (q m : ℕ) : LayerSchedule :=
  (signRankMismatchBank q m).routeInto (bitSource (2 ^ q)) (signCramerFlagCollect q m)

private theorem signRankMismatchBits_read {q m : ℕ}
    (input : Fin (signPrefixSource q).literalCount → Bool)
    (rank : Fin (2 ^ q) → ℕ)
    (h : ∀ (slot b : Fin (2 ^ q)),
      (signPrefixRankMasks q m).contents input (signPrefixRankMasks q m).depth
        (slot.val * (parallelDegreeMask q).width + b.val) = decide (b.val = rank slot))
    (k b : Fin (2 ^ q)) :
    let next : Fin (2 ^ q) := ⟨(k.val + 1) % (2 ^ q), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    (signRankMismatchBits q m).contents input (signRankMismatchBits q m).depth
      (k.val * 2 ^ q + b.val) = (!(decide (b.val = rank k)) && decide (b.val = rank next)) := by
  intro next
  let N := 2 ^ q
  let i : Fin (N * N) := ⟨k.val * N + b.val, block_address_lt k b⟩
  let left : Fin (2 * (N * N)) := ⟨i.val, i.isLt.trans_le (Nat.le_mul_of_pos_left _ (by decide))⟩
  have hright : N * N + i.val < 2 * (N * N) := by have hi := i.isLt; omega
  let right : Fin (2 * (N * N)) := ⟨N * N + i.val, hright⟩
  rw [LayerSchedule.routeInto_contents, bitSource_contents (i := i), signRankMismatchRoute,
    AddressedGate.eval, LayerSchedule.routeInto_contents, bitSource_contents (i := left),
    bitSource_contents (i := right)]
  have hr : ¬ N * N + i.val < N * N := by omega
  have hd : i.val / 2 ^ q = k.val := block_address_div k b
  have hm : i.val % 2 ^ q = b.val := block_address_mod k b
  have hLeft : signAdjacentMaskRoute q left.val =
      .neg (k.val * (parallelDegreeMask q).width + b.val) := by
    unfold signAdjacentMaskRoute
    dsimp only [left]
    rw [ite_eq_left (show i.val < 2 ^ q * 2 ^ q from i.isLt), hd, hm]
  have hRight : signAdjacentMaskRoute q right.val =
      .copy (next.val * (parallelDegreeMask q).width + b.val) := by
    unfold signAdjacentMaskRoute
    dsimp only [right]
    rw [ite_eq_right (show ¬ 2 ^ q * 2 ^ q + i.val < 2 ^ q * 2 ^ q from hr),
      Nat.add_sub_cancel_left, hd, hm]
  change ((signAdjacentMaskRoute q left.val).eval _ && (signAdjacentMaskRoute q right.val).eval _)
    = _
  rw [hLeft, hRight]
  change (!((signPrefixRankMasks q m).contents input (signPrefixRankMasks q m).depth
      (k.val * (parallelDegreeMask q).width + b.val)) &&
    (signPrefixRankMasks q m).contents input (signPrefixRankMasks q m).depth
      (next.val * (parallelDegreeMask q).width + b.val)) = _
  rw [h k b, h next b]

private theorem signRankMaskDifference {q : ℕ} (r s : ℕ) (hs : s < 2 ^ q) :
    (∃ b : Fin (2 ^ q), (!(decide (b.val = r)) && decide (b.val = s)) = true) ↔ r ≠ s := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb, he⟩ h
    exact hb (he.trans h.symm)
  · intro h
    exact ⟨⟨s, hs⟩, fun e => h e.symm, rfl⟩

/-- A physical row flag is true exactly when its consecutive one-hot masks differ. -/
theorem signRetainedRows_evalRanks {q m : ℕ} (hm : m + 1 ≤ 2 ^ q)
    (input : Fin (signPrefixSource q).literalCount → Bool)
    (rank : Fin (2 ^ q) → ℕ) (hfit : ∀ k, rank k < 2 ^ q)
    (h : ∀ (slot b : Fin (2 ^ q)),
      (signPrefixRankMasks q m).contents input (signPrefixRankMasks q m).depth
        (slot.val * (parallelDegreeMask q).width + b.val) = decide (b.val = rank slot))
    (i : Fin (2 ^ q)) :
    (signRetainedRows q m).circuit.eval input i =
      if hi : i.val < m then decide (rank i ≠ rank ⟨i.val + 1, by omega⟩) else false := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (signCramerFlagCollect q m i.val).eval _ = _
  by_cases hi : i.val < m
  · rw [signCramerFlagCollect, ite_eq_left hi, dite_eq_left hi, AddressedGate.eval]
    let B := balancedDisjunction q
    let next (k : Fin (2 ^ q)) : Fin (2 ^ q) :=
      ⟨(k.val + 1) % (2 ^ q), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    let args (k : Fin (2 ^ q)) (b : Fin B.literalCount) :=
      !decide (b.val = rank k) && decide (b.val = rank (next k))
    have hr (k : Fin (2 ^ q)) (b : Fin B.literalCount) :
        (signRankMismatchBits q m).contents input (signRankMismatchBits q m).depth
          (k.val * 2 ^ q + b.val) = args k b :=
      signRankMismatchBits_read input rank h k b
    let zero : Fin B.width := ⟨0, Nat.two_pow_pos _⟩
    have hRun := signBankPrefixRoute_contents (source := signRankMismatchBits q m)
      (stride := 2 ^ q) input args hr i zero
    change (signRankMismatchBank q m).contents input (signRankMismatchBank q m).depth
      (i.val * B.width + zero.val) = _
    rw [hRun]
    change B.contents _ B.depth ((0 : Fin B.resultCount).val) = _
    rw [← B.eval_eq_contents _ (0 : Fin B.resultCount), balancedDisjunction_eval]
    have hNext : next i = ⟨i.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq, args, hNext]
      exact signRankMaskDifference _ _ (hfit _))
  · rw [signCramerFlagCollect, ite_eq_right hi, dite_eq_right hi, AddressedGate.eval]

private theorem signAdjacentMasksDirectory {q m : List Bool → ℕ} (hq : UnaryFn q)
    (hm : DirectoryNat m) : LayerDirectory (fun x => signAdjacentMasks (q x) (m x)) := by
  let d := parallelDegreeMaskDirectory hq
  let n := DirectoryNat.twoPow hq
  let w := n.mul n
  apply (signPrefixRankMasksDirectory hq hm).routeInto
    (LayerDirectory.source ((DirectoryNat.constant 2).mul w))
  intro shape layer wire hs _ hi
  let N := n.comp hs
  let W := w.comp hs
  let stride := d.width.comp hs
  let k := hi.sub W
  let next := (((k.div N).add (DirectoryNat.constant 1)).mod N).mul stride
  exact .branch (hi.lt W) (.neg (((hi.div N).mul stride).add (hi.mod N)))
    (.copy (next.add (k.mod N)))

/-- The schedule that selects rank-increasing rows from the adjacent prefix masks has a
polynomial-time directory. -/
theorem signRetainedRowsDirectory {q m : List Bool → ℕ} (hq : UnaryFn q)
    (hm : DirectoryNat m) : LayerDirectory (fun x => signRetainedRows (q x) (m x)) := by
  let n := DirectoryNat.twoPow hq
  let w := n.mul n
  have hMismatch : LayerDirectory (fun x => signRankMismatchBits (q x) (m x)) := by
    apply (signAdjacentMasksDirectory hq hm).routeInto (LayerDirectory.source w)
    intro shape layer wire hs _ hi
    exact .conj hi ((w.comp hs).add hi)
  let D := balancedDisjunctionDirectory hq
  apply (hMismatch.routeInto (D.replicate n) (signBankPrefixRouter D n)).routeInto
    (LayerDirectory.source n)
  intro shape layer wire hs _ hi
  exact .branch (hi.lt (hm.comp hs)) (.copy (hi.mul (n.comp hs))) (DirectoryGate.constant false)

end RelativizedClasses
