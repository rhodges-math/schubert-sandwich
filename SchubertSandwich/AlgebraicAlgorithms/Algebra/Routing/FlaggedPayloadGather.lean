import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Directory
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.Output

/-! # Stable compaction driven by a physical flag circuit -/

namespace RelativizedClasses

open Complexity

/-- Run the flag schedule on its source prefix while carrying the payload rows. -/
abbrev flaggedPayloadFrame (S : LayerSchedule) (q width : ℕ) : LayerSchedule :=
  (bitSource (S.literalCount + 2 ^ q * width)).routeInto
    (S.carryAlong (2 ^ q * width))
    (S.carryRoute AddressedGate.copy (fun i => .copy (S.literalCount + i)))

/-- Read the flags from the first output bank and gather the retained payload rows. -/
abbrev flaggedPayloadGather (S : LayerSchedule) (q width : ℕ) : LayerSchedule :=
  stableCompactSchedule (flaggedPayloadFrame S q width) q width AddressedGate.copy
    (fun i => .copy (S.width + i))

/-- Pack the flag-circuit input and the row-major payload in one source. -/
def flaggedPayloadInputs {S : LayerSchedule} {q width : ℕ}
    (src : Fin S.literalCount → Bool) (data : Fin (2 ^ q * width) → Bool)
    (i : Fin (flaggedPayloadFrame S q width).literalCount) : Bool :=
  if h : i.val < S.literalCount then src ⟨i.val, h⟩ else data ⟨i.val - S.literalCount, by
    have hi := i.isLt
    change i.val < S.literalCount + 2 ^ q * width at hi
    omega⟩

private theorem flaggedPayloadFrame_contents {S : LayerSchedule} {q width : ℕ}
    (src : Fin S.literalCount → Bool) (data : Fin (2 ^ q * width) → Bool) :
    (flaggedPayloadFrame S q width).contents (flaggedPayloadInputs src data)
      (flaggedPayloadFrame S q width).depth =
    (S.carryAlong (2 ^ q * width)).contents (S.carryInputs src data) S.depth := by
  let input := flaggedPayloadInputs src data
  let source := bitSource (S.literalCount + 2 ^ q * width)
  have hCore : (fun i : Fin S.literalCount => (AddressedGate.copy i.val).eval
      (source.contents input 0)) = src := by
    funext i
    rw [AddressedGate.eval, bitSource_contents
      (i := ⟨i.val, i.isLt.trans_le (Nat.le_add_right _ _)⟩)]
    exact dite_eq_left i.isLt
  have hHold : (fun i : Fin (2 ^ q * width) => (AddressedGate.copy (S.literalCount + i.val)).eval
      (source.contents input 0)) = data := by
    funext i
    rw [AddressedGate.eval, bitSource_contents (i := ⟨_, Nat.add_lt_add_left i.isLt _⟩)]
    simp only [input, flaggedPayloadInputs, dite_eq_right (show ¬ S.literalCount + i.val <
      S.literalCount
      by omega), Nat.add_sub_cancel_left]
  rw [LayerSchedule.routeCarryAlong_contents, hCore, hHold]

/-- For an in-range slot the payload comes from the same index as the stable list filter. -/
theorem flaggedPayloadGather_getD {S : LayerSchedule} {q width : ℕ}
    (hS : 2 ^ q = S.resultCount) (src : Fin S.literalCount → Bool)
    (encode : Fin (2 ^ q) → Fin width → Bool) (rank default : Fin (2 ^ q)) (bit : Fin width)
    (active : rank.val < ((List.ofFn id).filter (fun j => S.circuit.eval src (j.cast hS))).length) :
    let data := (bitSource width).packBlocks encode
    (flaggedPayloadGather S q width).circuit.eval (flaggedPayloadInputs src data)
      ⟨rank.val * width + bit.val, block_address_lt rank bit⟩ =
    encode (((List.ofFn id).filter (fun j => S.circuit.eval src (j.cast hS))).getD rank.val default)
      bit := by
  intro data
  apply stableCompactSchedule_getD (flaggedPayloadInputs src data) id
    (fun j => S.circuit.eval src (j.cast hS)) encode default ?_ ?_ rank active bit
  · intro j
    have hWidth : j.val < S.width := (show j.val < S.resultCount from by rw [← hS]; exact j.isLt)
      |>.trans_le S.resultCount_le
    rw [AddressedGate.eval, flaggedPayloadFrame_contents, S.carryAlong_core src data hWidth]
    exact (S.eval_eq_contents src (j.cast hS)).symm
  · intro j b
    let k : Fin (2 ^ q * width) := ⟨j.val * width + b.val, block_address_lt j b⟩
    rw [AddressedGate.eval, flaggedPayloadFrame_contents, S.carryAlong_retained src data le_rfl k]
    simp only [data, LayerSchedule.packBlocks, k, block_address_div j b, block_address_mod j b,
      dite_eq_left b.isLt, id_eq]

private theorem prefixFlagCount_lt_filtered {n : ℕ} (flags : Fin n → Bool) (j : Fin n)
    (hp : flags j = true) : prefixFlagCount flags j < ((List.ofFn id).filter flags).length := by
  have hList : (List.ofFn flags).filter id = ((List.ofFn id).filter flags).map flags := by
    rw [show List.ofFn flags = (List.ofFn id).map flags from by rw [List.map_ofFn]; rfl,
      List.filter_map]
    rfl
  by_contra! hn
  have h := prefixFlagCount_getD flags id j hp false
  change ((List.ofFn flags).filter id).getD (prefixFlagCount flags j) false = flags j at h
  rw [hList, List.getD_eq_default _ _ (by rw [List.length_map]; exact hn)] at h
  exact Bool.false_ne_true (h.trans hp)

/-- Every absent output row is zero, including its recorded presence bit. -/
theorem flaggedPayloadGather_eval {S : LayerSchedule} {q width : ℕ}
    (hS : 2 ^ q = S.resultCount) (src : Fin S.literalCount → Bool)
    (encode : Fin (2 ^ q) → Fin width → Bool) (rank : Fin (2 ^ q)) (bit : Fin width) :
    let data := (bitSource width).packBlocks encode
    let flags := fun (j : Fin (2 ^ q)) => S.circuit.eval src (j.cast hS)
    (flaggedPayloadGather S q width).circuit.eval (flaggedPayloadInputs src data)
      ⟨rank.val * width + bit.val, block_address_lt rank bit⟩ =
    ((((List.ofFn id).filter flags)[rank.val]?).map (fun j => encode j bit)).getD false := by
  intro data flags
  by_cases h : rank.val < ((List.ofFn id).filter flags).length
  · rw [flaggedPayloadGather_getD hS src encode rank rank bit h, List.getD_eq_getElem _ _ h,
      List.getElem?_eq_getElem h]
    rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    have hp (j : Fin (2 ^ q)) : (AddressedGate.copy j.val).eval
        ((flaggedPayloadFrame S q width).contents (flaggedPayloadInputs src data)
          (flaggedPayloadFrame S q width).depth) = flags j := by
      have hWidth : j.val < S.width := (show j.val < S.resultCount from by rw [← hS]; exact j.isLt)
        |>.trans_le S.resultCount_le
      rw [AddressedGate.eval, flaggedPayloadFrame_contents, S.carryAlong_core src data hWidth]
      exact (S.eval_eq_contents src (j.cast hS)).symm
    have hd (j : Fin (2 ^ q * width)) : (AddressedGate.copy (S.width + j.val)).eval
        ((flaggedPayloadFrame S q width).contents (flaggedPayloadInputs src data)
          (flaggedPayloadFrame S q width).depth) = data j := by
      rw [AddressedGate.eval, flaggedPayloadFrame_contents, S.carryAlong_retained src data le_rfl j]
    rw [stableCompactSchedule_eval _ flags data hp hd rank bit]
    apply decide_eq_false
    rintro ⟨j, hj, hp, _⟩
    exact h (hj ▸ prefixFlagCount_lt_filtered flags j hp)

/-- The stable payload gather has a polynomial-time directory from the flag schedule and payload
width. -/
theorem flaggedPayloadGatherDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q width : List Bool → ℕ} (hq : UnaryFn q) (hw : DirectoryNat width) :
    LayerDirectory (fun x => flaggedPayloadGather (S x) (q x) (width x)) := by
  let n := (DirectoryNat.twoPow hq).mul hw
  let hSource := LayerDirectory.source (hS.literalCount.add n)
  have hFrame : LayerDirectory (fun x => flaggedPayloadFrame (S x) (q x) (width x)) :=
    hSource.routeCarryAlong hS n (fun _ _ hi => .copy hi)
      (fun hf _ hi => .copy ((hS.literalCount.comp hf).add hi))
  exact stableCompactDirectory hFrame hq hw (fun _ _ hi => .copy hi)
    (fun hf _ hi => .copy ((hS.width.comp hf).add hi))

end RelativizedClasses
