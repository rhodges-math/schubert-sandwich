import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.FlaggedPayloadGather
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignRowFlags

/-! # Gather the query and pattern tables from one padded moment bank -/

namespace RelativizedClasses

open Complexity

private abbrev patternGather (q m width : ℕ) : LayerSchedule :=
  flaggedPayloadGather (signCramerFlags q m) q width

private abbrev queryGather (q m width : ℕ) : LayerSchedule :=
  flaggedPayloadGather (signRowFlags q m) q width

/-- The source holds the matrix and moments, then the patterns, then the queries. -/
abbrev signTableCompressionSource (q wp wq : ℕ) : LayerSchedule :=
  bitSource ((signCramerSource q).literalCount + 2 ^ q * wp + 2 ^ q * wq)

/-- Carry the matrix-and-moment input and the query payloads past the pattern gather. -/
def signTableCompressionHold (q wp i : ℕ) : AddressedGate :=
  if i < (signCramerSource q).literalCount then .copy i else .copy (2 ^ q * wp + i)

private abbrev signPatternStage (q m wp wq : ℕ) : LayerSchedule :=
  let P := patternGather q m wp
  (signTableCompressionSource q wp wq).routeInto
    (P.carryAlong ((signCramerSource q).literalCount + 2 ^ q * wq))
    (P.carryRoute AddressedGate.copy (signTableCompressionHold q wp))

private abbrev signQueryStage (q m wp wq : ℕ) : LayerSchedule :=
  let P := patternGather q m wp
  let Q := queryGather q m wq
  (signPatternStage q m wp wq).routeInto (Q.carryAlong (2 ^ q * wp))
    (Q.carryRoute (fun i => .copy (P.width + i)) AddressedGate.copy)

/-- Select the compacted patterns first and the compacted queries immediately after them. -/
def signTableCompressionCollect (q m wp wq i : ℕ) : AddressedGate :=
  if i < 2 ^ q * wp then .copy ((queryGather q m wq).width + i)
  else .copy (i - 2 ^ q * wp)

/-- The two stable gathers produce consecutive pattern and query tables. -/
abbrev signTableCompression (q m wp wq : ℕ) : LayerSchedule :=
  (signQueryStage q m wp wq).routeInto (bitSource (2 ^ q * wp + 2 ^ q * wq))
    (signTableCompressionCollect q m wp wq)

/-- Pack the common flag-circuit source followed by both row-major payload banks. -/
def signTableCompressionInputs {q wp wq : ℕ}
    (src : Fin (signCramerSource q).literalCount → Bool)
    (p : Fin (2 ^ q * wp) → Bool) (s : Fin (2 ^ q * wq) → Bool)
    (wire : Fin (signTableCompressionSource q wp wq).literalCount) : Bool :=
  let boundary := (signCramerSource q).literalCount + 2 ^ q * wp
  if h : wire.val < boundary then flaggedPayloadInputs (S := signCramerSource q) src p ⟨wire.val, h⟩
  else s ⟨wire.val - boundary, by
    have h' : wire.val < boundary + 2 ^ q * wq := wire.isLt
    omega⟩

private theorem signPatternStage_contents {q m wp wq : ℕ}
    (src : Fin (signCramerSource q).literalCount → Bool)
    (p : Fin (2 ^ q * wp) → Bool) (s : Fin (2 ^ q * wq) → Bool) :
    let P := patternGather q m wp
    let Q := queryGather q m wq
    let input := signTableCompressionInputs src p s
    let pInput := flaggedPayloadInputs (S := signCramerFlags q m) src p
    let qInput := flaggedPayloadInputs (S := signRowFlags q m) src s
    (signPatternStage q m wp wq).contents input (signPatternStage q m wp wq).depth =
      (P.carryAlong Q.literalCount).contents (P.carryInputs pInput qInput) P.depth := by
  intro P Q input pInput qInput
  let Source := signTableCompressionSource q wp wq
  let L := (signCramerSource q).literalCount
  let W := 2 ^ q * wp
  have hp : (fun i : Fin P.literalCount => (AddressedGate.copy i.val).eval
      (Source.contents input 0)) = pInput := by
    funext i
    have hi : i.val < L + W := i.isLt
    rw [AddressedGate.eval, bitSource_contents (i := ⟨i.val, hi.trans_le (Nat.le_add_right _ _)⟩)]
    exact dite_eq_left hi
  have hq : (fun i : Fin Q.literalCount => (signTableCompressionHold q wp i.val).eval
      (Source.contents input 0)) = qInput := by
    funext i
    have hBound : i.val < L + 2 ^ q * wq := i.isLt
    by_cases h : i.val < L
    · have hW : i.val < L + W := h.trans_le (Nat.le_add_right _ _)
      rw [signTableCompressionHold, ite_eq_left h, AddressedGate.eval,
        bitSource_contents (i := ⟨i.val, hW.trans_le (Nat.le_add_right _ _)⟩)]
      have h' : i.val < matrixBitWidth q + 2 ^ q * 2 ^ q := h
      have hW' : i.val < matrixBitWidth q + 2 ^ q * 2 ^ q + 2 ^ q * wp := hW
      simp only [input, qInput, signTableCompressionInputs, flaggedPayloadInputs,
        dite_eq_left hW', dite_eq_left h']
    · have hh : W + i.val < L + W + 2 ^ q * wq := by omega
      have hn : ¬ W + i.val < L + W := by omega
      rw [signTableCompressionHold, ite_eq_right h, AddressedGate.eval,
        bitSource_contents (i := ⟨W + i.val, hh⟩)]
      change (if hi : W + i.val < L + W then
        flaggedPayloadInputs (S := signCramerSource q) src p ⟨W + i.val, hi⟩
        else s ⟨W + i.val - (L + W), by omega⟩) = qInput i
      rw [dite_eq_right hn]
      have he : W + i.val - (L + W) = i.val - L := by omega
      have h' : ¬ i.val < matrixBitWidth q + 2 ^ q * 2 ^ q := h
      simp only [qInput, flaggedPayloadInputs, dite_eq_right h', he]
      rfl
  rw [LayerSchedule.routeCarryAlong_contents, hp, hq]

private theorem signQueryStage_contents {q m wp wq : ℕ}
    (src : Fin (signCramerSource q).literalCount → Bool)
    (p : Fin (2 ^ q * wp) → Bool) (s : Fin (2 ^ q * wq) → Bool) :
    let P := patternGather q m wp
    let Q := queryGather q m wq
    let input := signTableCompressionInputs src p s
    let pInput := flaggedPayloadInputs (S := signCramerFlags q m) src p
    let qInput := flaggedPayloadInputs (S := signRowFlags q m) src s
    let selected := P.circuit.eval pInput
    (signQueryStage q m wp wq).contents input (signQueryStage q m wp wq).depth =
      (Q.carryAlong (2 ^ q * wp)).contents (Q.carryInputs qInput selected) Q.depth := by
  intro P Q input pInput qInput selected
  rw [LayerSchedule.routeCarryAlong_contents, signPatternStage_contents]
  have hp : (fun i : Fin Q.literalCount => (AddressedGate.copy (P.width + i.val)).eval
      ((P.carryAlong Q.literalCount).contents (P.carryInputs pInput qInput) P.depth)) = qInput := by
    funext i
    exact P.carryAlong_retained pInput qInput le_rfl i
  have hq : (fun i : Fin (2 ^ q * wp) => (AddressedGate.copy i.val).eval
      ((P.carryAlong Q.literalCount).contents (P.carryInputs pInput qInput) P.depth))
        = selected := by
    funext i
    rw [AddressedGate.eval, P.carryAlong_core pInput qInput (i.isLt.trans_le P.resultCount_le)]
    exact (P.eval_eq_contents pInput i).symm
  rw [hp, hq]

/-- Read a pattern bit from the first gathered output bank. -/
theorem signTableCompression_pattern {q m wp wq : ℕ}
    (src : Fin (signCramerSource q).literalCount → Bool)
    (p : Fin (2 ^ q * wp) → Bool) (s : Fin (2 ^ q * wq) → Bool) (i : Fin (2 ^ q * wp)) :
    (signTableCompression q m wp wq).circuit.eval (signTableCompressionInputs src p s)
      ⟨i.val, i.isLt.trans_le (Nat.le_add_right _ _)⟩ =
    (patternGather q m wp).circuit.eval (flaggedPayloadInputs src p) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    signTableCompressionCollect, ite_eq_left i.isLt, AddressedGate.eval, signQueryStage_contents]
  exact (queryGather q m wq).carryAlong_retained _ _ le_rfl i

/-- Read a query bit from the second gathered output bank. -/
theorem signTableCompression_query {q m wp wq : ℕ}
    (src : Fin (signCramerSource q).literalCount → Bool)
    (p : Fin (2 ^ q * wp) → Bool) (s : Fin (2 ^ q * wq) → Bool) (i : Fin (2 ^ q * wq)) :
    (signTableCompression q m wp wq).circuit.eval (signTableCompressionInputs src p s)
      ⟨2 ^ q * wp + i.val, Nat.add_lt_add_left i.isLt _⟩ =
    (queryGather q m wq).circuit.eval (flaggedPayloadInputs src s) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    signTableCompressionCollect, ite_eq_right (by omega : ¬ 2 ^ q * wp + i.val < 2 ^ q * wp),
    Nat.add_sub_cancel_left, AddressedGate.eval, signQueryStage_contents]
  let Q := queryGather q m wq
  rw [Q.carryAlong_core _ _ (i.isLt.trans_le Q.resultCount_le)]
  exact (Q.eval_eq_contents _ i).symm

/-- Read a complete pattern row by rank, including the zero tail. -/
theorem signTableCompression_patternAt {q m wp wq : ℕ}
    (src : Fin (signCramerSource q).literalCount → Bool)
    (p : Fin (2 ^ q) → Fin wp → Bool) (s : Fin (2 ^ q) → Fin wq → Bool)
    (rank : Fin (2 ^ q)) (bit : Fin wp) :
    let dataP := (bitSource wp).packBlocks p
    let dataQ := (bitSource wq).packBlocks s
    let slot : Fin (2 ^ q * wp) := ⟨rank.val * wp + bit.val, block_address_lt rank bit⟩
    let flags := (signCramerFlags q m).circuit.eval src
    (signTableCompression q m wp wq).circuit.eval (signTableCompressionInputs src dataP dataQ)
      ⟨slot.val, slot.isLt.trans_le (Nat.le_add_right _ _)⟩ =
      ((((List.ofFn id).filter flags)[rank.val]?).map (fun j => p j bit)).getD false := by
  intro dataP dataQ slot flags
  rw [signTableCompression_pattern src dataP dataQ slot]
  exact flaggedPayloadGather_eval (S := signCramerFlags q m) rfl src p rank bit

/-- Read a complete query row by rank, including the zero tail. -/
theorem signTableCompression_queryAt {q m wp wq : ℕ}
    (src : Fin (signCramerSource q).literalCount → Bool)
    (p : Fin (2 ^ q) → Fin wp → Bool) (s : Fin (2 ^ q) → Fin wq → Bool)
    (rank : Fin (2 ^ q)) (bit : Fin wq) :
    let dataP := (bitSource wp).packBlocks p
    let dataQ := (bitSource wq).packBlocks s
    let slot : Fin (2 ^ q * wq) := ⟨rank.val * wq + bit.val, block_address_lt rank bit⟩
    let flags := (signRowFlags q m).circuit.eval src
    (signTableCompression q m wp wq).circuit.eval (signTableCompressionInputs src dataP dataQ)
      ⟨2 ^ q * wp + slot.val, Nat.add_lt_add_left slot.isLt _⟩ =
      ((((List.ofFn id).filter flags)[rank.val]?).map (fun j => s j bit)).getD false := by
  intro dataP dataQ slot flags
  rw [signTableCompression_query src dataP dataQ slot]
  exact flaggedPayloadGather_eval (S := signRowFlags q m) rfl src s rank bit

/-- Compute the directory for the two stable gathers and their final output routing. -/
theorem signTableCompressionDirectory {q m wp wq : List Bool → ℕ}
    (hq : UnaryFn q) (hm : DirectoryNat m) (hp : DirectoryNat wp) (hh : DirectoryNat wq) :
    LayerDirectory (fun x => signTableCompression (q x) (m x) (wp x) (wq x)) := by
  let N := DirectoryNat.twoPow hq
  let L := ((N.mul N).mul N).add (N.mul N)
  let Wp := N.mul hp
  let Wq := N.mul hh
  let P := flaggedPayloadGatherDirectory (signCramerFlagsDirectory hq hm) hq hp
  let Q := flaggedPayloadGatherDirectory (signRowFlagsDirectory hq hm) hq hh
  have hP : LayerDirectory (fun x => signPatternStage (q x) (m x) (wp x) (wq x)) := by
    apply (LayerDirectory.source ((L.add Wp).add Wq)).routeCarryAlong P (L.add Wq)
      (fun _ _ hi => .copy hi)
    intro shape layer wire hs _ hi
    exact .branch (hi.lt (L.comp hs)) (.copy hi) (.copy ((Wp.comp hs).add hi))
  have hQ : LayerDirectory (fun x => signQueryStage (q x) (m x) (wp x) (wq x)) :=
    hP.routeCarryAlong Q Wp (fun hs _ hi => .copy ((P.width.comp hs).add hi)) (fun _ _ hi =>
      .copy hi)
  apply hQ.routeInto (LayerDirectory.source (Wp.add Wq))
  intro shape layer wire hs _ hi
  let split := Wp.comp hs
  exact .branch (hi.lt split) (.copy ((Q.width.comp hs).add hi)) (.copy (hi.sub split))

/-- The compression depth is the sum of both gather depths plus three routing layers. -/
theorem signTableCompression_depth (q m wp wq : ℕ) :
    (signTableCompression q m wp wq).depth =
      (patternGather q m wp).depth + (queryGather q m wq).depth + 3 := by
  change 0 + (1 + (patternGather q m wp).depth) + (1 + (queryGather q m wq).depth) + (1 + 0) = _
  omega

end RelativizedClasses
