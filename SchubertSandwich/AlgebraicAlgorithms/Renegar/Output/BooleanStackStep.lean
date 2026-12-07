import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Moment.MatchDirectory
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.PrefixInstructionReads

/-! # One backward Boolean stack transition -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The six alternatives are false, true, an atom read, negation, conjunction and disjunction. -/
def qeBooleanStackAlternative (capacity slot op : ℕ) : AddressedGate :=
  if slot = 0 then
    if op = 1 then .constant true
    else if op = 2 then .copy (capacity + 3)
    else if op = 3 then .neg 0
    else if op = 4 then .conj 0 1
    else if op = 5 then .disj 0 1
    else .constant false
  else if op < 3 then .copy (slot - 1)
  else if op = 3 then .copy slot
  else if op < 6 ∧ slot + 1 < capacity then .copy (slot + 1)
  else .constant false

/-- Compute the gate for one stack slot and candidate opcode from compact addresses. -/
theorem qeBooleanStackAlternative_directory {capacity slot op : List Bool → ℕ}
    (hc : DirectoryNat capacity) (hs : DirectoryNat slot) (ho : DirectoryNat op) :
    DirectoryGate (fun x => qeBooleanStackAlternative (capacity x) (slot x) (op x)) := by
  let c := DirectoryNat.constant
  let hFalse := DirectoryGate.constant false
  let top := DirectoryGate.branch (ho.eq (c 1)) (.constant true)
    (.branch (ho.eq (c 2)) (.copy (hc.add (c 3)))
      (.branch (ho.eq (c 3)) (.neg (c 0)) (.branch (ho.eq (c 4)) (.conj (c 0) (c 1))
        (.branch (ho.eq (c 5)) (.disj (c 0) (c 1)) hFalse))))
  let next := hs.add (c 1)
  exact .branch (hs.eq (c 0)) top
    (.branch (ho.lt (c 3)) (.copy (hs.sub (c 1))) (.branch (ho.eq (c 3)) (.copy hs)
      (.branch ((ho.lt (c 6)).and (next.lt hc)) (.copy next) hFalse)))

/-- Prepare the alternatives and the three equality literals for each of eight opcode slots. -/
def qeBooleanStackStepGate (capacity layer wire : ℕ) : AddressedGate :=
  let W := capacity * 8
  let off := wire - W
  if layer = 0 then
    if wire < W then qeBooleanStackAlternative capacity (wire / 8) (wire % 8)
    else if (off / 3).testBit (off % 3) then .copy (capacity + off % 3) else .neg
      (capacity + off % 3)
  else if W ≤ wire ∧ off % 3 = 0 then
    .conj wire (wire + (if layer = 1 then 1 else 2))
  else .copy wire

/-- Prepare the eight opcode alternatives and their matching flags in three layers. -/
abbrev qeBooleanStackStepFrame (capacity : ℕ) : LayerSchedule where
  width := capacity * 8 + 24
  depth := 3
  literalCount := capacity + 4
  resultCount := capacity * 8 + 24
  literalCount_le := by omega
  resultCount_le := le_rfl
  gate := qeBooleanStackStepGate capacity

/-- Address the stack alternatives and the opcode equality gates. -/
theorem qeBooleanStackStepFrame_directory {capacity : List Bool → ℕ} (hc : DirectoryNat capacity) :
    LayerDirectory (fun x => qeBooleanStackStepFrame (capacity x)) := by
  let c := DirectoryNat.constant
  let w := (hc.mul (c 8)).add (c 24)
  refine ⟨hc.add (c 4), w, c 3, w, ?_⟩
  intro shape layer wire hf hl hi
  let cap := hc.comp hf
  let W := cap.mul (c 8)
  let off := hi.sub W
  let j := off.mod (c 3)
  let a := cap.add j
  let first := DirectoryGate.branch (hi.lt W)
    (qeBooleanStackAlternative_directory cap (hi.div (c 8)) (hi.mod (c 8)))
    (.branch ((off.div (c 3)).testBit j) (.copy a) (.neg a))
  let step := DirectoryNat.branch (hl.eq (c 1)) (c 1) (c 2)
  exact .branch (hl.eq (c 0)) first
    (.branch ((W.le hi).and (j.eq (c 0))) (.conj hi (hi.add step)) (.copy hi))

/-- Locate the matching flag for the opcode alternative at the given wire. -/
def qeBooleanStackOpcodeFlag (capacity wire : ℕ) : ℕ :=
  capacity * 8 + (wire % 8) * 3

/-- Exactly one opcode contributes to each stack slot on well-formed input. -/
abbrev qeBooleanStackStepSchedule (capacity : ℕ) : LayerSchedule :=
  let flag := qeBooleanStackOpcodeFlag capacity
  sturmSelectionSchedule (qeBooleanStackStepFrame capacity) 3 capacity flag flag flag id

/-- Compute the directory of an opcode-selected stack transition. -/
theorem qeBooleanStackStepSchedule_directory {capacity : List Bool → ℕ} (hc : DirectoryNat
    capacity) :
    LayerDirectory (fun x => qeBooleanStackStepSchedule (capacity x)) := by
  have hFlag : SturmBitAddress (fun x => qeBooleanStackOpcodeFlag (capacity x)) := by
    intro shape wire hf hw
    exact (((hc.comp hf).mul (.constant 8)).add ((hw.mod (.constant 8)).mul (.constant 3)))
  exact sturmSelectionScheduleDirectory (qeBooleanStackStepFrame_directory hc) (.const 3) hc
    hFlag hFlag hFlag (fun _ h => h)

/-- A stack transition has depth nine for every stack capacity. -/
theorem qeBooleanStackStepSchedule_depth (capacity : ℕ) : (qeBooleanStackStepSchedule
    capacity).depth = 9 := rfl

/-- Stack bits, low-to-high opcode bits, then the preselected atom truth value. -/
def qeBooleanStackStepBits {capacity : ℕ} (stack : ℕ → Bool) (tag : ℕ) (value : Bool)
    (j : Fin (qeBooleanStackStepFrame capacity).literalCount) : Bool :=
  if j.val < capacity then stack j.val
  else if j.val < capacity + 3 then tag.testBit (j.val - capacity)
  else value

private theorem qeBooleanStackStepFrame_next {capacity : ℕ}
    (input : Fin (qeBooleanStackStepFrame capacity).literalCount → Bool) {l i : ℕ}
    (hl : l < 3) (hi : i < capacity * 8 + 24) :
    let S := qeBooleanStackStepFrame capacity
    S.contents input (l + 1) i = (qeBooleanStackStepGate capacity l i).eval (S.contents
      input l) := by
  intro S
  exact ite_eq_left ⟨hl, hi⟩

private theorem qeBooleanStackStepFrame_alternative {capacity : ℕ}
    (input : Fin (qeBooleanStackStepFrame capacity).literalCount → Bool) (i : Fin capacity)
      (op : Fin 8) :
    let S := qeBooleanStackStepFrame capacity
    S.contents input S.depth (i.val * 8 + op.val) =
      (qeBooleanStackAlternative capacity i.val op.val).eval (S.contents input 0) := by
  intro S
  have hLow : i.val * 8 + op.val < capacity * 8 := block_address_lt i op
  have hWide : i.val * 8 + op.val < capacity * 8 + 24 := hLow.trans_le (Nat.le_add_right _ _)
  have hOff : ¬ (capacity * 8 ≤ i.val * 8 + op.val ∧ (i.val * 8 + op.val - capacity * 8) % 3 = 0) :=
    fun h => (Nat.not_le_of_gt hLow h.1)
  have hstep (l : ℕ) (hl : l < 3) (hn : l ≠ 0) :
      S.contents input (l + 1) (i.val * 8 + op.val) = S.contents input l (i.val * 8 + op.val) := by
    rw [qeBooleanStackStepFrame_next input hl hWide]
    simp only [qeBooleanStackStepGate, hn, hOff, ite_false, AddressedGate.eval, S]
  rw [show S.depth = 3 by rfl, hstep 2 (by decide) (by decide), hstep 1 (by decide) (by decide),
    qeBooleanStackStepFrame_next input (show 0 < 3 by decide) hWide]
  simp only [qeBooleanStackStepGate, ite_true, hLow, block_address_div i op, block_address_mod i op,
    S]

private theorem qeBooleanStackStepFrame_literal {capacity : ℕ} (stack : ℕ → Bool) (tag : ℕ)
    (value : Bool)
    (op : Fin 8) (b : Fin 3) :
    let S := qeBooleanStackStepFrame capacity
    let input := qeBooleanStackStepBits stack tag value
    S.contents input 1 (capacity * 8 + (op.val * 3 + b.val)) =
      decide (tag.testBit b.val = op.val.testBit b.val) := by
  intro S input
  have hOff : op.val * 3 + b.val < 24 := block_address_lt op b
  have hi : capacity * 8 + (op.val * 3 + b.val) < capacity * 8 + 24 := Nat.add_lt_add_left hOff _
  have hn : ¬ capacity * 8 + (op.val * 3 + b.val) < capacity * 8 := by omega
  have he : capacity * 8 + (op.val * 3 + b.val) - capacity * 8 = op.val * 3 + b.val := by omega
  have hAddr : (qeBooleanStackStepFrame capacity).contents input 0 (capacity + b.val)
    = tag.testBit b.val := by
    have hB := b.isLt
    have press : capacity + b.val < capacity + 4 := by omega
    have hout : ¬ capacity + b.val < capacity := by omega
    rw [LayerSchedule.contents, dite_eq_left press]
    simp only [input, qeBooleanStackStepBits, hout, Nat.add_lt_add_left hB capacity, ite_false,
      ite_true,
      Nat.add_sub_cancel_left]
  rw [qeBooleanStackStepFrame_next input (show 0 < 3 by decide) hi]
  simp only [qeBooleanStackStepGate, ite_true, hn, ite_false, he, block_address_div op b,
    block_address_mod op b]
  cases op.val.testBit b.val <;> simp [AddressedGate.eval, hAddr]

private theorem qeBooleanStackStepFrame_flag {capacity : ℕ} (stack : ℕ → Bool) {tag : ℕ}
    (hTag : tag < 8) (value : Bool) (op : Fin 8) :
    let S := qeBooleanStackStepFrame capacity
    let input := qeBooleanStackStepBits stack tag value
    S.contents input S.depth (capacity * 8 + op.val * 3) = decide (tag = op.val) := by
  intro S input
  let a := capacity * 8 + op.val * 3
  have hAddr (b : Fin 3) : a + b.val < capacity * 8 + 24 := by
    have hh := block_address_lt op b
    change op.val * 3 + b.val < 24 at hh
    dsimp only [a]
    omega
  have hStep (l : ℕ) (hl : l < 3) (hn : l ≠ 0) (b : Fin 3) :
      S.contents input (l + 1) (a + b.val) =
        if b.val = 0 then (S.contents input l a && S.contents input l (a + if l = 1 then 1 else 2))
        else S.contents input l (a + b.val) := by
    have he : a + b.val - capacity * 8 = op.val * 3 + b.val := by dsimp [a]; omega
    have hle : capacity * 8 ≤ a + b.val := by dsimp [a]; omega
    rw [qeBooleanStackStepFrame_next input hl (hAddr b)]
    simp only [qeBooleanStackStepGate, hn, hle, true_and, he, block_address_mod op b, ite_false]
    by_cases hzero : b.val = 0
    · rw [ite_eq_left hzero, ite_eq_left hzero, hzero, Nat.add_zero, AddressedGate.eval]
    · rw [ite_eq_right hzero, ite_eq_right hzero, AddressedGate.eval]
  have h0 (b : Fin 3) : S.contents input 1 (a + b.val) = decide (tag.testBit b.val = op.val.testBit
    b.val) := by
    simpa only [a, Nat.add_assoc] using qeBooleanStackStepFrame_literal (capacity := capacity)
      stack tag value op b
  have h1 := hStep 1 (by decide) (by decide) (0 : Fin 3)
  have h2 := hStep 1 (by decide) (by decide) (2 : Fin 3)
  have h3 := hStep 2 (by decide) (by decide) (0 : Fin 3)
  change S.contents input 2 a = (S.contents input 1 a && S.contents input 1 (a + 1)) at h1
  change S.contents input 2 (a + 2) = S.contents input 1 (a + 2) at h2
  change S.contents input 3 a = (S.contents input 2 a && S.contents input 2 (a + 2)) at h3
  change S.contents input 3 a = _
  have h₀ : S.contents input 1 a = decide (tag.testBit 0 = op.val.testBit 0) := h0 0
  have h₁ : S.contents input 1 (a + 1) = decide (tag.testBit 1 = op.val.testBit 1) := h0 1
  have h₂ : S.contents input 1 (a + 2) = decide (tag.testBit 2 = op.val.testBit 2) := h0 2
  rw [h3, h1, h2, h₀, h₁, h₂]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h₂⟩
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 3
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> assumption
    · have hK : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hk)
      exact (Nat.testBit_lt_two_pow (hTag.trans_le hK)).trans
        (Nat.testBit_lt_two_pow (op.isLt.trans_le hK)).symm
  · intro h
    simp only [h, true_and]

/-- A transition writes the selected opcode's alternative at each stack position. -/
theorem qeBooleanStackStepSchedule_read {capacity : ℕ} (stack : ℕ → Bool) (tag : Fin 8)
    (value : Bool) (slot : Fin capacity) :
    let S := qeBooleanStackStepSchedule capacity
    let input := qeBooleanStackStepBits stack tag.val value
    S.contents input S.depth slot.val =
      (qeBooleanStackAlternative capacity slot.val tag.val).eval
        ((qeBooleanStackStepFrame capacity).contents input 0) := by
  intro S input
  let F := qeBooleanStackStepFrame capacity
  let flag := qeBooleanStackOpcodeFlag capacity
  have hSelect := sturmSelectionSchedule_eval (S := F) (p := 3) flag flag flag id input slot
  have hContent := (S.eval_eq_contents input slot).symm.trans hSelect
  rw [hContent]
  have hFlag (term : Fin 8) : F.contents input F.depth (flag (slot.val * 8 + term.val)) =
      decide (tag.val = term.val) := by
    simp only [flag, qeBooleanStackOpcodeFlag, block_address_mod slot term]
    exact qeBooleanStackStepFrame_flag stack tag.isLt value term
  have hAlt (term : Fin 8) : F.contents input F.depth (id (slot.val * 8 + term.val)) =
      (qeBooleanStackAlternative capacity slot.val term.val).eval (F.contents input 0) :=
    qeBooleanStackStepFrame_alternative input slot term
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨term, he, _, _, ht⟩
    have hEq : term = tag := Fin.ext (of_decide_eq_true ((hFlag term).symm.trans he)).symm
    subst term
    exact (hAlt tag).symm.trans ht
  · intro h
    have hf := (hFlag tag).trans (show decide (tag.val = tag.val) = true from decide_eq_true rfl)
    exact ⟨tag, hf, hf, hf, (hAlt tag).trans h⟩

end RelativizedClasses
