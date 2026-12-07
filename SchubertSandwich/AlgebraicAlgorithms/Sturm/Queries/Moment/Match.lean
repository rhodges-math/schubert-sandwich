import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadSelect
import Mathlib.Data.Nat.Bitwise

/-! # Candidate rows match their packed sparse query IDs -/

namespace RelativizedClasses

/-- Addresses of the required bits in the current register frame. -/
structure SturmMomentRegisters where
  /-- The address of a row's activity flag. -/
  active : ℕ → ℕ
  /-- The address of a bit of the row's binary query index. -/
  queryBit : ℕ → ℕ → ℕ
  /-- The address of a bit in a stored moment word. -/
  wordBit : ℕ → ℕ → ℕ

/-- An enabled row carries a binary index into the already evaluated query bank. -/
structure SturmMomentKeyReads {q t : ℕ} (E : SturmMomentRegisters) (read : ℕ → Bool)
    (active : Fin (2 ^ q) → Bool) (id : Fin (2 ^ q) → Fin (2 ^ t)) : Prop where
  enabled (row : Fin (2 ^ q)) : read (E.active row.val) = active row
  identifier (row : Fin (2 ^ q)) (hRow : active row = true) (k : ℕ) (hk : k < t) :
    read (E.queryBit row.val k) = (id row).val.testBit k

/-- Compare the true binary key and add the inactivity test as the last term. -/
def sturmMomentMismatchRoute (t : ℕ) (E : SturmMomentRegisters) (wire : ℕ) : AddressedGate :=
  let size := 2 ^ t
  let slot := wire / size
  let row := slot / size
  let query := slot % size
  let bit := wire % size
  if bit < t then
    if query.testBit bit then .neg (E.queryBit row bit) else .copy (E.queryBit row bit)
  else if bit = t then .neg (E.active row)
  else .constant false

/-- Allocate a parallel disjunction for each pair of a moment row and a query address. -/
abbrev sturmMomentMismatchWorkers (q t : ℕ) : LayerSchedule :=
  (balancedDisjunction t).replicate (2 ^ q * 2 ^ t)

/-- Compute all row-to-query mismatch flags and carry the original source registers. -/
def sturmMomentMismatchFrame (S : LayerSchedule) (q t : ℕ) (E : SturmMomentRegisters)
    : LayerSchedule :=
  let K := sturmMomentMismatchWorkers q t
  S.routeInto (K.carryAlong S.width) (K.carryRoute (sturmMomentMismatchRoute t E)
    AddressedGate.copy)

/-- Complement mismatch flags to obtain matches and copy the retained source suffix. -/
def sturmMomentMatchRoute (q t wire : ℕ) : AddressedGate :=
  let count := 2 ^ q * 2 ^ t
  if wire < count then .neg (wire * 2 ^ t)
  else .copy ((sturmMomentMismatchWorkers q t).width + (wire - count))

/-- Put the match table first and retain the entire input frame beside it. -/
def sturmMomentMatchFrame (S : LayerSchedule) (q t : ℕ) (E : SturmMomentRegisters)
    : LayerSchedule :=
  (sturmMomentMismatchFrame S q t E).routeInto (bitSource (2 ^ q * 2 ^ t + S.width))
    (sturmMomentMatchRoute q t)

private theorem sturmMomentMismatch_frame (S : LayerSchedule) (q t : ℕ) (E : SturmMomentRegisters)
    (input : Fin S.literalCount → Bool) :
    let T := sturmMomentMismatchFrame S q t E
    let K := sturmMomentMismatchWorkers q t
    let args := fun i : Fin K.literalCount => (sturmMomentMismatchRoute t E i.val).eval
      (S.contents input S.depth)
    let saved := fun i : Fin S.width => S.contents input S.depth i.val
    T.contents input T.depth = (K.carryAlong S.width).contents (K.carryInputs args saved) K.depth :=
  LayerSchedule.routeCarryAlong_contents S (sturmMomentMismatchWorkers q t) S.width
    (sturmMomentMismatchRoute t E) AddressedGate.copy input

private theorem sturmMomentMismatch_test {q t : ℕ} (E : SturmMomentRegisters) (read : ℕ → Bool)
    (active : Fin (2 ^ q) → Bool) (id : Fin (2 ^ q) → Fin (2 ^ t))
    (h : SturmMomentKeyReads E read active id) (row : Fin (2 ^ q)) (query : Fin (2 ^ t)) :
    let slot : Fin (2 ^ q * 2 ^ t) := ⟨row.val * 2 ^ t + query.val, block_address_lt row query⟩
    (∃ bit : Fin (2 ^ t), (sturmMomentMismatchRoute t E (slot.val * 2 ^ t + bit.val)).eval read
      = true) ↔
      ¬ (active row = true ∧ id row = query) := by
  intro slot
  have hActiveTerm (b : Bool) (hRow : active row = b) :
      (sturmMomentMismatchRoute t E (slot.val * 2 ^ t + t)).eval read = !b := by
    let i : Fin (2 ^ t) := ⟨t, Nat.lt_two_pow_self⟩
    unfold sturmMomentMismatchRoute
    dsimp only
    rw [show (slot.val * 2 ^ t + t) / 2 ^ t = slot.val from block_address_div slot i,
      show (slot.val * 2 ^ t + t) % 2 ^ t = t from block_address_mod slot i,
      show slot.val / 2 ^ t = row.val from block_address_div row query,
      ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, AddressedGate.eval, h.enabled row, hRow]
  have hBit (bit : Fin (2 ^ t)) (hRow : active row = true) :
      (sturmMomentMismatchRoute t E (slot.val * 2 ^ t + bit.val)).eval read = true ↔
        bit.val < t ∧ (id row).val.testBit bit.val ≠ query.val.testBit bit.val := by
    unfold sturmMomentMismatchRoute
    dsimp only
    rw [block_address_div slot bit, block_address_mod slot bit,
      show slot.val / 2 ^ t = row.val from block_address_div row query,
      show slot.val % 2 ^ t = query.val from block_address_mod row query]
    by_cases hb : bit.val < t
    · rw [ite_eq_left hb]
      cases hq : query.val.testBit bit.val <;> cases hi : (id row).val.testBit bit.val <;>
        simp [hi, hb, AddressedGate.eval, h.identifier row hRow bit.val hb]
    · rw [ite_eq_right hb]
      by_cases he : bit.val = t
      · rw [ite_eq_left he, AddressedGate.eval, h.enabled row, hRow]
        simp [hb]
      · rw [ite_eq_right he, AddressedGate.eval]
        simp [hb]
  cases hRow : active row with
  | false =>
    constructor
    · intro _ hbad
      exact Bool.false_ne_true hbad.1
    · exact fun _ => ⟨⟨t, Nat.lt_two_pow_self⟩, hActiveTerm false hRow⟩
  | true =>
    constructor
    · rintro ⟨bit, ht⟩ hbad
      exact (hBit bit hRow).mp ht |>.2 (congrArg (fun j : Fin (2 ^ t) => j.val.testBit
        bit.val) hbad.2)
    · intro hBad
      have hNe : id row ≠ query := fun he => hBad ⟨rfl, he⟩
      have existsBit : ∃ bit < t, (id row).val.testBit bit ≠ query.val.testBit bit := by
        by_contra! hab
        apply hNe
        apply Fin.ext
        apply Nat.eq_of_testBit_eq
        intro bit
        by_cases ht : bit < t
        · exact hab bit ht
        · have hPow : 2 ^ t ≤ 2 ^ bit := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt ht)
          exact (Nat.testBit_lt_two_pow ((id row).isLt.trans_le hPow)).trans
            (Nat.testBit_lt_two_pow (query.isLt.trans_le hPow)).symm
      obtain ⟨bit, ht, hneq⟩ := existsBit
      let i : Fin (2 ^ t) := ⟨bit, ht.trans Nat.lt_two_pow_self⟩
      exact ⟨i, (hBit i hRow).mpr ⟨ht, hneq⟩⟩

private theorem sturmMomentMismatch_value {q t : ℕ} {S : LayerSchedule} (E : SturmMomentRegisters)
    (input : Fin S.literalCount → Bool) (active : Fin (2 ^ q) → Bool) (id : Fin (2 ^ q) → Fin
      (2 ^ t))
    (h : SturmMomentKeyReads E (S.contents input S.depth) active id)
    (row : Fin (2 ^ q)) (query : Fin (2 ^ t)) :
    let T := sturmMomentMismatchFrame S q t E
    T.contents input T.depth ((row.val * 2 ^ t + query.val) * 2 ^ t) =
      decide (¬ (active row = true ∧ id row = query)) := by
  intro T
  let V := balancedDisjunction t
  let K := sturmMomentMismatchWorkers q t
  let slot : Fin (2 ^ q * 2 ^ t) := ⟨row.val * 2 ^ t + query.val, block_address_lt row query⟩
  let zero : Fin V.width := ⟨0, Nat.two_pow_pos t⟩
  let args := fun slot : Fin (2 ^ q * 2 ^ t) => fun b : Fin V.literalCount =>
    (sturmMomentMismatchRoute t E (slot.val * 2 ^ t + b.val)).eval (S.contents input S.depth)
  have he : (fun i : Fin K.literalCount => (sturmMomentMismatchRoute t E i.val).eval
      (S.contents input S.depth)) = V.packBlocks args := by
    funext i
    obtain ⟨j, b, hi⟩ := exists_block_address i
    rw [show i = ⟨j.val * V.width + b.val, block_address_lt j b⟩ from Fin.ext hi]
    have hDiv : (j.val * V.width + b.val) / V.width = j.val := block_address_div j b
    have hMod : (j.val * V.width + b.val) % V.width = b.val := block_address_mod j b
    simp only [LayerSchedule.packBlocks, hDiv, hMod, dite_eq_left (show b.val < V.literalCount
      from b.isLt), args]
    rfl
  rw [sturmMomentMismatch_frame S q t E input, he, ← Nat.add_zero (slot.val * 2 ^ t)]
  refine (K.carryAlong_core _ _ (block_address_lt slot zero)).trans
    ((V.replicate_contents args V.depth slot zero).trans
      ((V.eval_eq_contents (args slot) (0 : Fin 1)).symm.trans
        ((balancedDisjunction_eval (args slot)).trans ?_)))
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact sturmMomentMismatch_test E _ active id h row query

/-- The match is true exactly at the enabled row's selected word. -/
theorem sturmMomentMatch_read {q t : ℕ} {S : LayerSchedule} (E : SturmMomentRegisters)
    (input : Fin S.literalCount → Bool) (active : Fin (2 ^ q) → Bool) (id : Fin (2 ^ q) → Fin
      (2 ^ t))
    (h : SturmMomentKeyReads E (S.contents input S.depth) active id)
    (row : Fin (2 ^ q)) (query : Fin (2 ^ t)) :
    let T := sturmMomentMatchFrame S q t E
    T.contents input T.depth (row.val * 2 ^ t + query.val) =
      decide (active row = true ∧ id row = query) := by
  intro T
  let K := sturmMomentMismatchFrame S q t E
  let slot : Fin (2 ^ q * 2 ^ t) := ⟨row.val * 2 ^ t + query.val, block_address_lt row query⟩
  let i := slot.castLE (Nat.le_add_right (2 ^ q * 2 ^ t) S.width)
  have hRoute := LayerSchedule.routeInto_contents K (bitSource (2 ^ q * 2 ^ t + S.width))
    (sturmMomentMatchRoute q t) input
  refine (congrFun hRoute i.val).trans ((bitSource_contents _ i).trans ?_)
  have hGate : sturmMomentMatchRoute q t i.val = .neg (slot.val * 2 ^ t) :=
    ite_eq_left (show i.val < 2 ^ q * 2 ^ t from slot.isLt)
  change (sturmMomentMatchRoute q t i.val).eval (K.contents input K.depth) = _
  rw [hGate, AddressedGate.eval]
  have he := sturmMomentMismatch_value E input active id h row query
  change (!(K.contents input K.depth (slot.val * 2 ^ t))) = _
  change K.contents input K.depth (slot.val * 2 ^ t) = _ at he
  rw [he]
  by_cases hx : active row = true ∧ id row = query <;> simp [hx]

/-- The match frame keeps the source register values after the row-to-query match bits. -/
theorem sturmMomentMatch_retained {q t : ℕ} {S : LayerSchedule} (E : SturmMomentRegisters)
    (input : Fin S.literalCount → Bool) (i : ℕ) :
    let T := sturmMomentMatchFrame S q t E
    T.contents input T.depth (2 ^ q * 2 ^ t + i) = S.contents input S.depth i := by
  intro T
  let K := sturmMomentMismatchFrame S q t E
  let n := 2 ^ q * 2 ^ t
  let V := bitSource (n + S.width)
  have he := LayerSchedule.routeInto_contents K V (sturmMomentMatchRoute q t) input
  change T.contents input T.depth = _ at he
  rw [he]
  by_cases hi : i < S.width
  · let j : Fin V.literalCount := ⟨n + i, Nat.add_lt_add_left hi _⟩
    refine (bitSource_contents _ j).trans ?_
    have hj : ¬ j.val < n := Nat.not_lt.mpr (Nat.le_add_right n i)
    have hGate : sturmMomentMatchRoute q t j.val = .copy ((sturmMomentMismatchWorkers q
      t).width + i) :=
      (ite_eq_right hj).trans (congrArg (fun z => AddressedGate.copy ((sturmMomentMismatchWorkers
        q t).width + z))
        (Nat.add_sub_cancel_left n i))
    change (sturmMomentMatchRoute q t j.val).eval (K.contents input K.depth) = _
    rw [hGate, AddressedGate.eval, sturmMomentMismatch_frame S q t E input]
    exact (sturmMomentMismatchWorkers q t).carryAlong_retained _ _ le_rfl ⟨i, hi⟩
  · have hn : ¬ n + i < V.width := fun h => hi (Nat.lt_of_add_lt_add_left h)
    refine (contents_zero_outside V _ V.depth _ hn).trans ?_
    exact (contents_zero_outside S input S.depth i hi).symm

end RelativizedClasses
