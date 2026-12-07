import SchubertSandwich.AlgebraicAlgorithms.Algebra.FirstPassingDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.MaskedBankReadout
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.RationalChoice
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.BitSourcePair

/-! # Tests layer: first valid passing slot of a fixed slot bank

The first passing split is selected from the fixed bank of candidate slots.

* `firstSlotIndex flags` is the least index whose flag is set (as `List.find?` over `finRange`).
* `optionalSlots_find?_join`: scanning fixed `Option` slots with the pass test gives the value at
the
  first valid passing slot; with `firstRationalSplitFromSlots'` this is `chooseRationalNeffSplit`.
* `firstSlotSelect t w`: from `2 ^ t` flags followed by `2 ^ t` slot-major records of `w` bits,
  output bit `0` = some flag is set, bits `1 + b` = bit `b` of the record at the first set flag
  (all zero when no flag is set). Contents lemma `firstSlotSelect_contents`, directory lemma
  `firstSlotSelectDirectory`.
-/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-! ## The first set flag and the first passing optional slot -/

/-- The least index whose flag is set. -/
def firstSlotIndex {n : ℕ} (flags : Fin n → Bool) : Option (Fin n) :=
  (List.finRange n).find? flags

/-- The first positive slot is the stated slot if every earlier flag is false. -/
theorem firstSlotIndex_eq_some {n : ℕ} {flags : Fin n → Bool} {j : Fin n}
    (hj : flags j = true) (hbefore : ∀ i : Fin n, i.val < j.val → flags i = false) :
    firstSlotIndex flags = some j := by
  unfold firstSlotIndex
  cases hk : (List.finRange n).find? flags with
  | none =>
    rw [List.find?_eq_none] at hk
    exact absurd hj (by simpa using hk j (List.mem_finRange j))
  | some k =>
    rw [List.find?_eq_some_iff_getElem] at hk
    obtain ⟨hkflag, idx, hidx, hget, hprev⟩ := hk
    have hkval : k.val = idx := by
      rw [← hget, List.getElem_finRange]
      rfl
    rcases lt_trichotomy j.val k.val with hlt | heq | hgt
    · have hlen : j.val < (List.finRange n).length := by rw [List.length_finRange]; exact j.isLt
      have h := hprev j.val (by omega)
      have hjget : (List.finRange n)[j.val]'hlen = j := by
        rw [List.getElem_finRange]
        rfl
      rw [hjget, hj] at h
      exact absurd h (by decide)
    · exact congrArg some (Fin.ext heq.symm)
    · rw [hbefore k hgt] at hkflag
      exact absurd hkflag (by decide)

/-- If all flags are false, there is no selected slot. -/
theorem firstSlotIndex_eq_none {n : ℕ} {flags : Fin n → Bool} (h : ∀ i, flags i = false) :
    firstSlotIndex flags = none := by
  unfold firstSlotIndex
  rw [List.find?_eq_none]
  intro i _
  simp [h i]

/-- A selected slot has its flag set and precedes every other set flag. -/
theorem firstSlotIndex_spec {n : ℕ} (flags : Fin n → Bool) (j : Fin n) :
    firstSlotIndex flags = some j ↔
      (flags j = true ∧ ∀ i : Fin n, i.val < j.val → flags i = false) := by
  constructor
  · intro h
    by_contra hn
    by_cases hex : ∃ i, flags i = true
    · -- the least set index
      classical
      let k := Nat.find (show ∃ m, ∃ h : m < n, flags ⟨m, h⟩ = true from
        let ⟨i, hi⟩ := hex; ⟨i.val, i.isLt, hi⟩)
      have hk := Nat.find_spec (show ∃ m, ∃ h : m < n, flags ⟨m, h⟩ = true from
        let ⟨i, hi⟩ := hex; ⟨i.val, i.isLt, hi⟩)
      obtain ⟨hkn, hkf⟩ := hk
      have hmin : ∀ i : Fin n, i.val < k → flags i = false := by
        intro i hi
        have := Nat.find_min (show ∃ m, ∃ h : m < n, flags ⟨m, h⟩ = true from
          let ⟨i, hi⟩ := hex; ⟨i.val, i.isLt, hi⟩) hi
        simp only [not_exists] at this
        simpa using this i.isLt
      have e := firstSlotIndex_eq_some (j := ⟨k, hkn⟩) hkf hmin
      rw [h] at e
      cases e
      exact hn ⟨hkf, hmin⟩
    · rw [firstSlotIndex_eq_none (fun i => by simpa using (not_exists.mp hex) i)] at h
      cases h
  · rintro ⟨hj, hb⟩
    exact firstSlotIndex_eq_some hj hb

/-- A masked-out slot never passes the candidate test (`optionalCandidatePass`, restated). -/
def optionalSlotPass {α : Type*} (p : α → Bool) : Option α → Bool
  | none => false
  | some a => p a

/-- Testing optional slots for a match agrees with searching their present entries in order. -/
theorem optionalSlotPass_list {α : Type*} (p : α → Bool) (slots : List (Option α)) :
    ((slots.find? (optionalSlotPass p)).join) = (slots.filterMap id).find? p := by
  induction slots with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | none => exact ih
    | some a =>
      by_cases h : p a = true
      · simp [optionalSlotPass, h]
      · simp [optionalSlotPass, h, ih]

/-- Scanning fixed slots: the first set pass flag of the slots carries the selected value. -/
theorem optionalSlots_find?_join {α : Type*} (p : α → Bool) {n : ℕ} (slots : Fin n → Option α) :
    (List.ofFn slots).find? (optionalSlotPass p) =
      (firstSlotIndex (fun i => optionalSlotPass p (slots i))).map slots := by
  rw [List.ofFn_eq_map, List.find?_map]
  rfl

/-- The value at the first valid passing slot is the first passing element of the slot list. -/
theorem firstSlot_value {α : Type*} (p : α → Bool) {n : ℕ} (slots : Fin n → Option α) :
    (firstSlotIndex (fun i => optionalSlotPass p (slots i))).bind slots =
      ((List.ofFn slots).filterMap id).find? p := by
  rw [← optionalSlotPass_list, optionalSlots_find?_join]
  cases firstSlotIndex (fun i => optionalSlotPass p (slots i)) <;> rfl

/-- The split selection is read from any slot layout of the option list. -/
theorem firstRationalSplitFromSlots' (P : Polynomial ℚ) (first last : ℤ) (cap δ radius : ℚ)
    {count : ℕ} (choices : Fin count → Option RationalNeffSplit)
    (hchoices : (List.ofFn choices).filterMap id = rationalNeffSplitOptions P first last cap δ) :
    (firstSlotIndex (fun i => optionalSlotPass (rationalNeffSplitPass P cap δ radius)
      (choices i))).bind
      choices = chooseRationalNeffSplit P first last cap δ radius := by
  rw [firstSlot_value, hchoices, chooseRationalNeffSplit]

/-! ## The selection schedule -/

/-- Flags first, then slot-major records (`slot * w + bit`). -/
def firstSlotInputs {t w : ℕ} (flags : Fin (2 ^ t) → Bool) (records : Fin (2 ^ t) → Fin w → Bool) :
    Fin (2 ^ t + 2 ^ t * w) → Bool :=
  (bitSource (2 ^ t)).carryInputs flags ((bitSource w).packBlocks records)

/-- Stage one: the one-hot first-passing mask with all records carried along. -/
abbrev firstSlotMaskStage (t w : ℕ) : LayerSchedule :=
  (bitSource (2 ^ t + 2 ^ t * w)).routeInto ((firstPassingSchedule t).carryAlong (2 ^ t * w))
    ((firstPassingSchedule t).carryRoute AddressedGate.copy (fun k => .copy (2 ^ t + k)))

/-- Load the mask and the bit-major records, with a constant true bit prepended to every record. -/
def firstSlotBankRoute (t w wire : ℕ) : AddressedGate :=
  if wire < 2 ^ t then .copy wire
  else
    let k := wire - 2 ^ t
    if k / 2 ^ t = 0 then .constant true
    else .copy ((firstPassingSchedule t).width + ((k % 2 ^ t) * w + (k / 2 ^ t - 1)))

/-- Output bit `0`: a flag is set; bits `1 + b`: the record at the first set flag. -/
abbrev firstSlotSelect (t w : ℕ) : LayerSchedule :=
  (firstSlotMaskStage t w).routeInto (maskedBankSchedule t (w + 1)) (firstSlotBankRoute t w)

/-- The record with a prepended found bit. -/
def foundRecord {t w : ℕ} (records : Fin (2 ^ t) → Fin w → Bool) (j : Fin (2 ^ t)) (b : Fin
    (w + 1)) : Bool :=
  if h : b.val = 0 then true else records j ⟨b.val - 1, by have := b.isLt; omega⟩

private theorem firstSlotMaskStage_read {t w : ℕ} (flags : Fin (2 ^ t) → Bool)
    (records : Fin (2 ^ t) → Fin w → Bool) :
    let S := firstSlotMaskStage t w
    let F := firstPassingSchedule t
    (∀ i : Fin (2 ^ t), S.contents (firstSlotInputs flags records) S.depth i.val =
        F.circuit.eval flags i) ∧
      ∀ (j : Fin (2 ^ t)) (b : Fin w),
        S.contents (firstSlotInputs flags records) S.depth (F.width + (j.val * w + b.val)) =
          records j b := by
  intro S F
  let src := bitSource (2 ^ t + 2 ^ t * w)
  let input := firstSlotInputs flags records
  have run := src.routeCarryAlong_contents F (2 ^ t * w) AddressedGate.copy
    (fun k => .copy (2 ^ t + k)) input
  have hcore : (fun i : Fin F.literalCount => (AddressedGate.copy i.val).eval (src.contents
    input src.depth)) =
      flags := by
    funext i
    have hL : F.literalCount = 2 ^ t := rfl
    have h := bitSource_append_first (m := 2 ^ t) (n := 2 ^ t * w) flags
      ((bitSource w).packBlocks records) ⟨i.val, hL ▸ i.isLt⟩
    exact h
  have hhold : (fun k : Fin (2 ^ t * w) => (AddressedGate.copy (2 ^ t + k.val)).eval
      (src.contents input src.depth)) = (bitSource w).packBlocks records := by
    funext k
    change src.contents input 0 (2 ^ t + k.val) = _
    exact bitSource_append_second flags ((bitSource w).packBlocks records) k
  change S.contents input S.depth = _ at run
  rw [hcore, hhold] at run
  refine ⟨fun i => ?_, fun j b => ?_⟩
  · rw [run]
    have hi : i.val < F.width := by
      have h1 := i.isLt
      have h2 : 2 ^ t ≤ F.width := F.resultCount_le
      omega
    rw [F.carryAlong_core _ _ hi, ← F.eval_eq_contents flags i]
  · rw [run]
    let k : Fin (2 ^ t * w) := ⟨j.val * w + b.val, block_address_lt j b⟩
    change (F.carryAlong (2 ^ t * w)).contents _ F.depth (F.width + k.val) = _
    rw [F.carryAlong_retained _ _ le_rfl k]
    change (bitSource w).packBlocks records ⟨j.val * w + b.val, _⟩ = _
    unfold LayerSchedule.packBlocks
    simp only [block_address_div j b, block_address_mod j b, dite_eq_left b.isLt]

private theorem firstSlotBankRoute_load {t w : ℕ} (flags : Fin (2 ^ t) → Bool)
    (records : Fin (2 ^ t) → Fin w → Bool) :
    let S := firstSlotMaskStage t w
    let mask := (firstPassingSchedule t).circuit.eval flags
    (fun i : Fin (maskedBankSchedule t (w + 1)).literalCount =>
      (firstSlotBankRoute t w i.val).eval (S.contents (firstSlotInputs flags records) S.depth)) =
      maskedBankInputs mask (foundRecord records) := by
  intro S mask
  obtain ⟨hmask, hrec⟩ := firstSlotMaskStage_read flags records
  funext i
  have e := bitSource_contents ((bitSource (2 ^ t)).carryInputs mask
    ((bitSource (2 ^ t)).packBlocks fun b j => foundRecord records j b)) i
  unfold maskedBankInputs
  rw [← e]
  by_cases hi : i.val < 2 ^ t
  · rw [firstSlotBankRoute, ite_eq_left hi, AddressedGate.eval]
    have hc := bitSource_append_first (m := 2 ^ t) (n := (w + 1) * 2 ^ t) mask
      ((bitSource (2 ^ t)).packBlocks fun b j => foundRecord records j b) ⟨i.val, hi⟩
    rw [hmask ⟨i.val, hi⟩]
    exact hc.symm
  · rw [firstSlotBankRoute, ite_eq_right hi]
    have hlt : i.val - 2 ^ t < (w + 1) * 2 ^ t := by
      have := i.isLt
      change i.val < 2 ^ t + (w + 1) * 2 ^ t at this
      omega
    let k : Fin ((w + 1) * 2 ^ t) := ⟨i.val - 2 ^ t, hlt⟩
    have hc := bitSource_append_second (m := 2 ^ t) (n := (w + 1) * 2 ^ t) mask
      ((bitSource (2 ^ t)).packBlocks fun b j => foundRecord records j b) k
    have hidx : i.val = 2 ^ t + k.val := by change i.val = 2 ^ t + (i.val - 2 ^ t); omega
    rw [hidx, hc]
    have hdiv : k.val / 2 ^ t < w + 1 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mpr k.isLt
    have hpack : (bitSource (2 ^ t)).packBlocks (fun b j => foundRecord records j b) k =
        foundRecord records ⟨k.val % 2 ^ t, Nat.mod_lt _ (Nat.two_pow_pos t)⟩ ⟨k.val / 2 ^ t,
          hdiv⟩ := by
      unfold LayerSchedule.packBlocks
      simp only [dite_eq_left (Nat.mod_lt k.val (Nat.two_pow_pos t))]
    rw [hpack]
    dsimp only
    rw [Nat.add_sub_cancel_left]
    by_cases h0 : k.val / 2 ^ t = 0
    · rw [ite_eq_left h0, AddressedGate.eval, foundRecord, dite_eq_left h0]
    · rw [ite_eq_right h0, AddressedGate.eval, foundRecord, dite_eq_right h0]
      have h1 : 1 ≤ k.val / 2 ^ t := Nat.pos_of_ne_zero h0
      exact hrec ⟨k.val % 2 ^ t, Nat.mod_lt _ (Nat.two_pow_pos t)⟩
        ⟨k.val / 2 ^ t - 1, Nat.sub_lt_left_of_lt_add h1 (Nat.add_comm w 1 ▸ hdiv)⟩

/-- The selection output, bit by bit. -/
theorem firstSlotSelect_contents {t w : ℕ} (flags : Fin (2 ^ t) → Bool)
    (records : Fin (2 ^ t) → Fin w → Bool) (b : Fin (w + 1)) :
    (firstSlotSelect t w).contents (firstSlotInputs flags records) (firstSlotSelect t
      w).depth b.val =
      match firstSlotIndex flags with
      | none => false
      | some j => foundRecord records j b := by
  have hroute := (firstSlotMaskStage t w).routeInto_contents (maskedBankSchedule t (w + 1))
    (firstSlotBankRoute t w) (firstSlotInputs flags records)
  rw [hroute, firstSlotBankRoute_load, ← LayerSchedule.eval_eq_contents]
  rw [maskedBankSchedule_eval]
  have hmask (j : Fin (2 ^ t)) : (firstPassingSchedule t).circuit.eval flags j = true ↔
      firstSlotIndex flags = some j := by
    rw [firstPassingSchedule_eval, firstSlotIndex_spec]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and,
      Bool.not_eq_true]
  cases hfirst : firstSlotIndex flags with
  | none =>
    apply decide_eq_false
    rintro ⟨j, hj, _⟩
    rw [hmask, hfirst] at hj
    cases hj
  | some j =>
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨k, hk, hr⟩
      rw [hmask, hfirst] at hk
      cases hk
      exact hr
    · intro hr
      exact ⟨j, (hmask j).mpr hfirst, hr⟩

/-! ## Uniformity -/

/-- The first passing packed slot circuit has a uniform connection directory. -/
theorem firstSlotSelectDirectory {t w : List Bool → ℕ} (ht : UnaryFn t) (hw : DirectoryNat w) :
    LayerDirectory (fun x => firstSlotSelect (t x) (w x)) := by
  have n := DirectoryNat.twoPow ht
  have F := firstPassingDirectory ht
  have H : LayerDirectory (fun x => firstSlotMaskStage (t x) (w x)) := by
    refine LayerDirectory.routeCarryAlong (LayerDirectory.source (n.add (n.mul hw))) F
      (n.mul hw) ?_ ?_
    · intro shape layer wire _ _ hwire
      exact .copy hwire
    · intro shape layer wire hs _ hwire
      exact .copy ((n.comp hs).add hwire)
  apply H.routeInto (maskedBankDirectory ht (hw.add (DirectoryNat.constant 1)))
  intro shape layer wire hs _ hwire
  let N := n.comp hs
  let W := hw.comp hs
  let Fw := F.width.comp hs
  let k := hwire.sub N
  refine DirectoryGate.equal (f := fun x => if wire x < 2 ^ t (shape x) then .copy (wire x)
    else if (wire x - 2 ^ t (shape x)) / 2 ^ t (shape x) = 0 then .constant true
    else .copy ((firstPassingSchedule (t (shape x))).width +
      (((wire x - 2 ^ t (shape x)) % 2 ^ t (shape x)) * w (shape x) +
        ((wire x - 2 ^ t (shape x)) / 2 ^ t (shape x) - 1)))) ?_ (fun x => rfl)
  refine .branch (hwire.lt N) (.copy hwire) ?_
  refine .branch ((k.div N).eq (DirectoryNat.constant 0)) (DirectoryGate.constant true) ?_
  exact .copy (Fw.add (((k.mod N).mul W).add ((k.div N).sub (DirectoryNat.constant 1))))

/-- First-slot selection adds the masked-bank and first-passing depths with two routing layers. -/
theorem firstSlotSelect_depth (t w : ℕ) :
    (firstSlotSelect t w).depth =
      (firstPassingSchedule t).depth + 1 + (maskedBankSchedule t (w + 1)).depth + 1 := by
  simp only []
  omega

end RelativizedClasses
