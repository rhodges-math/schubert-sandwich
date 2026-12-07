import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.CompactSignRows
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Keep the projected coefficients beside the compacted sign profile table -/

namespace RelativizedClasses

open PolynomialSystems Complexity

/-- The compaction circuit reads the source registers in their original order. -/
abbrev qeCompactSignWorker (width q atoms : ℕ) (flags payload : ℕ → AddressedGate) :
    LayerSchedule :=
  stableCompactSchedule (bitSource width) q (1 + 2 * atoms) flags payload

/-- Stable compaction copies the original source registers into a separate carried prefix. -/
abbrev qeCompactSignFrame (source : LayerSchedule) (q atoms : ℕ)
    (flags payload : ℕ → AddressedGate) : LayerSchedule :=
  let T := qeCompactSignWorker source.width q atoms flags payload
  source.routeInto (T.carryAlong source.width) (T.carryRoute AddressedGate.copy AddressedGate.copy)

/-- The profile prefix uses stable list order and the side bank preserves every source bit. -/
theorem qeCompactSignFrame_contents {source : LayerSchedule} {q atoms : ℕ}
    {flags payload : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (items : Fin (2 ^ q) → QESignCandidate atoms)
    (hp : ∀ i : Fin (2 ^ q),
      (flags i.val).eval (source.contents input source.depth) = (items i).1)
    (hd : ∀ (i : Fin (2 ^ q)) (bit : Fin (1 + 2 * atoms)), (items i).1 = true →
      (payload (i.val * (1 + 2 * atoms) + bit.val)).eval (source.contents input source.depth) =
        qeRetainedRowBits (items i).2 bit) :
    let T := qeCompactSignWorker source.width q atoms flags payload
    let S := qeCompactSignFrame source q atoms flags payload
    let read := S.contents input S.depth
    (∀ (r : Fin (2 ^ q)) (b : Fin (1 + 2 * atoms)),
      read (r.val * (1 + 2 * atoms) + b.val) =
        (((qeAcceptedRows items)[r.val]?).map (fun row => qeRetainedRowBits row b)).getD false)
    ∧ ∀ i : Fin source.width, read (T.width + i.val) = source.contents input source.depth
      i.val := by
  let T := qeCompactSignWorker source.width q atoms flags payload
  let read := source.contents input source.depth
  let packed := fun i : Fin source.width => read i.val
  let S := qeCompactSignFrame source q atoms flags payload
  have hFrame : S.contents input S.depth =
      (T.carryAlong source.width).contents (T.carryInputs packed packed) T.depth :=
    source.routeCarryAlong_contents T source.width AddressedGate.copy AddressedGate.copy input
  have hSource : (bitSource source.width).contents packed 0 = read := by
    funext i
    by_cases hi : i < source.width
    · exact bitSource_contents packed ⟨i, hi⟩
    · exact (contents_zero_outside (bitSource source.width) packed 0 i hi).trans
        (contents_zero_outside source input source.depth i hi).symm
  change (∀ (r : Fin (2 ^ q)) (b : Fin (1 + 2 * atoms)),
    S.contents input S.depth _ = _) ∧ _
  rw [hFrame]
  constructor
  · intro r b
    let i : Fin T.resultCount := ⟨r.val * (1 + 2 * atoms) + b.val, block_address_lt r b⟩
    have hi : i.val < T.width := i.isLt.trans_le T.resultCount_le
    change (T.carryAlong source.width).contents (T.carryInputs packed packed) T.depth i.val = _
    rw [T.carryAlong_core packed packed hi, ← T.eval_eq_contents packed i]
    exact qeCompactSignRows_eval (source := bitSource source.width) (flags := flags)
      (payload := payload) packed items
      (fun j => by rw [hSource]; exact hp j) (fun j b ok => by rw [hSource]; exact hd j b ok) r b
  · intro i
    exact T.carryAlong_retained packed packed le_rfl i

/-- Read the two sign flags and the row presence directly from the compact bank. -/
theorem qePackedSignRows_flags {read : ℕ → Bool} {atoms capacity : ℕ}
    {rows : List (Fin atoms → SignType)}
    (hRead : ∀ (r : Fin capacity) (b : Fin (1 + 2 * atoms)),
      read (r.val * (1 + 2 * atoms) + b.val) =
        ((rows[r.val]?).map (fun row => qeRetainedRowBits row b)).getD false) :
    (∀ r : Fin capacity, read (r.val * (1 + 2 * atoms)) = (rows[r.val]?).isSome) ∧
    ∀ (r : Fin capacity) (i : Fin atoms) (profile : Fin atoms → SignType),
      rows[r.val]? = some profile →
      let start := r.val * (1 + 2 * atoms)
      read (start + (1 + (2 * i.val + 0))) = decide (profile i = .pos) ∧
      read (start + (1 + (2 * i.val + 1))) = decide (profile i = .zero) := by
  constructor
  · intro r
    have h := hRead r (⟨0, by omega⟩ : Fin (1 + 2 * atoms))
    change read (r.val * (1 + 2 * atoms) + 0) = _ at h
    rw [Nat.add_zero] at h
    rw [h]
    cases rows[r.val]? <;> rfl
  · intro r i profile hProfile
    have hTag (tag : Fin 2) :
        read (r.val * (1 + 2 * atoms) + (1 + (2 * i.val + tag.val))) =
          decide (profile i = if tag.val = 0 then .pos else .zero) := by
      have hb : 2 * i.val + tag.val < 2 * atoms := by
        simpa only [Nat.mul_comm] using block_address_lt i tag
      let bit : Fin (1 + 2 * atoms) := ⟨1 + (2 * i.val + tag.val), Nat.add_lt_add_left hb _⟩
      have h := hRead r bit
      change read (r.val * (1 + 2 * atoms) + (1 + (2 * i.val + tag.val))) = _ at h
      rw [h, hProfile, Option.map_some, Option.getD_some]
      exact qeRetainedRowBits_tag profile i tag
    exact ⟨hTag 0, hTag 1⟩

/-- The accepted rows and the copied coefficient bank have a compact directory. -/
theorem qeCompactSignFrame_directory {source : List Bool → LayerSchedule} (hs : LayerDirectory
    source)
    {q atoms : List Bool → ℕ} (hq : UnaryFn q) (ha : DirectoryNat atoms)
    {flags payload : List Bool → ℕ → AddressedGate}
    (hf : DirectoryRouter fun x _ i => flags x i)
    (hp : DirectoryRouter fun x _ i => payload x i) :
    LayerDirectory (fun x => qeCompactSignFrame (source x) (q x) (atoms x) (flags x) (payload x)) :=
  hs.routeCarryAlong (stableCompactDirectory (LayerDirectory.source hs.width) hq
    ((DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul ha)) hf hp) hs.width
    (fun _ _ h => .copy h) (fun _ _ h => .copy h)

end RelativizedClasses
