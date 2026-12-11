import SchubertSandwich.RelativizedClasses.AdvisedPairBuild
import Complexitylib.Models.TuringMachine.Tape.Encoding
import Mathlib.Data.Fintype.Option

/-! # Reading a paired input onto two separate work tapes -/

namespace RelativizedClasses

open Complexity
open scoped Classical

private inductive SplitPhase
  | first
  | second (bit : Bool)
  | suffix
  | done
  deriving DecidableEq

private def splitPhaseEquiv : SplitPhase ≃ Option (Option (Option Bool)) where
  toFun
    | .first => none
    | .suffix => some none
    | .done => some (some none)
    | .second b => some (some (some b))
  invFun
    | none => .first
    | some none => .suffix
    | some (some none) => .done
    | some (some (some b)) => .second b
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (_ | (_ | (_ | b))) <;> rfl

private instance : Fintype SplitPhase := Fintype.ofEquiv _ splitPhaseEquiv.symm

/-- Decode an input pair onto its two designated work tapes. -/
def splitPairMachine {n : ℕ} (left right : Fin n) : TM n where
  Q := SplitPhase
  qstart := .first
  qhalt := .done
  δ := fun phase input work output =>
    match phase with
    | .first =>
      if h : input = Γ.zero ∨ input = Γ.one then
        (.second (input == Γ.one), fun i => TM.readBackWrite (work i), TM.readBackWrite output,
          Dir3.right, fun i => TM.idleDir (work i), TM.idleDir output)
      else TM.allReadBack .done input work output
    | .second b =>
      if input = Γ.ofBool b then
        (.first, fun i => if i = left then Γw.ofBool b else TM.readBackWrite (work i),
          TM.readBackWrite output,
          Dir3.right, fun i => if i = left then Dir3.right else TM.idleDir (work i),
            TM.idleDir output)
      else if (!b) && (input == Γ.one) then
        (.suffix, fun i => TM.readBackWrite (work i), TM.readBackWrite output,
          Dir3.right, fun i => TM.idleDir (work i), TM.idleDir output)
      else TM.allReadBack .done input work output
    | .suffix =>
      if h : input = Γ.zero ∨ input = Γ.one then
        (.suffix, fun i => if i = right then Γw.ofBool (input == Γ.one) else
          TM.readBackWrite (work i),
          TM.readBackWrite output, Dir3.right,
          fun i => if i = right then Dir3.right else TM.idleDir (work i), TM.idleDir output)
      else TM.allReadBack .done input work output
    | .done => TM.allReadBack .done input work output
  δ_right_of_start := by
    intro phase input work output
    cases phase <;> dsimp only
    · split
      · exact ⟨fun _ => rfl, fun _ => TM.idleDir_right_of_start, TM.idleDir_right_of_start⟩
      · exact TM.rightOfStart_allReadBack ..
    · split
      · refine ⟨fun _ => rfl, fun i hi => ?_, TM.idleDir_right_of_start⟩
        dsimp only
        by_cases he : i = left
        · rw [ite_eq_left he]
        · rw [ite_eq_right he, TM.idleDir_right_of_start hi]
      · split
        · exact ⟨fun _ => rfl, fun _ => TM.idleDir_right_of_start, TM.idleDir_right_of_start⟩
        · exact TM.rightOfStart_allReadBack ..
    · split
      · refine ⟨fun _ => rfl, fun i hi => ?_, TM.idleDir_right_of_start⟩
        dsimp only
        by_cases he : i = right
        · rw [ite_eq_left he]
        · rw [ite_eq_right he, TM.idleDir_right_of_start hi]
      · exact TM.rightOfStart_allReadBack ..
    · exact TM.rightOfStart_allReadBack ..

private def unread (t : Tape) (word : List Bool) : Prop :=
  ∀ i, t.cells (t.head + i) = (word[i]?.map Γ.ofBool).getD Γ.blank

private theorem unread_cons {t : Tape} {b : Bool} {tail : List Bool} (h : unread t (b :: tail)) :
    t.read = Γ.ofBool b ∧ unread (t.move Dir3.right) tail := by
  refine ⟨?_, fun i => ?_⟩
  · simpa only [Tape.read, Nat.add_zero, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some] using h 0
  · change t.cells (t.head + 1 + i) = _
    simpa only [Nat.add_right_comm, Nat.add_assoc, List.getElem?_cons_succ] using h (i + 1)

private theorem unread_nil {t : Tape} (h : unread t []) : t.read = Γ.blank := by
  simpa only [Tape.read, Nat.add_zero, List.getElem?_nil, Option.map_none,
    Option.getD_none] using h 0

private theorem unread_init (bits : List Bool) :
    unread ((Tape.init (bits.map Γ.ofBool)).move Dir3.right) bits := by
  intro i
  change (Tape.init (bits.map Γ.ofBool)).cells (1 + i) = _
  simp [Tape.init, List.getElem?_map]

private theorem split_first {n : ℕ} {left right : Fin n}
    (input : Tape) (work : Fin n → Tape) (output : Tape) (bit : Bool)
    (hi : input.read = Γ.ofBool bit)
    (hw : ∀ i, (work i).read ≠ Γ.start) (ho : output.read ≠ Γ.start) :
    (splitPairMachine left right).step ⟨SplitPhase.first, input, work, output⟩ =
      some ⟨SplitPhase.second bit, input.move Dir3.right, work, output⟩ := by
  have hw' := fun i => TM.transitionTape_eq_self (hw i)
  have ho' := TM.transitionTape_eq_self ho
  unfold TM.transitionTape at hw' ho'
  cases bit <;> simp [TM.step, splitPairMachine, hi, Γ.ofBool] <;> exact ⟨funext hw', ho'⟩

private def writeBit {n : ℕ} (work : Fin n → Tape) (index : Fin n) (bit : Bool) : Fin n → Tape :=
  fun i => if i = index then (work i).writeAndMove (Γ.ofBool bit) Dir3.right else work i

private theorem split_double {n : ℕ} {left right : Fin n}
    (input : Tape) (work : Fin n → Tape) (output : Tape) (bit : Bool)
    (hi : input.read = Γ.ofBool bit)
    (hw : ∀ i, (work i).read ≠ Γ.start) (ho : output.read ≠ Γ.start) :
    (splitPairMachine left right).step ⟨SplitPhase.second bit, input, work, output⟩ =
      some ⟨SplitPhase.first, input.move Dir3.right, writeBit work left bit, output⟩ := by
  have hw' := fun i => TM.transitionTape_eq_self (hw i)
  have ho' := TM.transitionTape_eq_self ho
  unfold TM.transitionTape at hw' ho'
  have he : (Γw.ofBool bit).toΓ = Γ.ofBool bit := by cases bit <;> rfl
  simp only [TM.step, splitPairMachine, hi, ↓reduceIte, ho']
  refine congrArg some (Cfg.ext rfl rfl ?_ rfl)
  funext i
  by_cases h : i = left
  · simp only [writeBit, h, ↓reduceIte, he]
  · simp only [writeBit, h, ↓reduceIte, hw']

private theorem split_delimiter {n : ℕ} {left right : Fin n}
    (input : Tape) (work : Fin n → Tape) (output : Tape)
    (hi : input.read = Γ.one) (hw : ∀ i, (work i).read ≠ Γ.start) (ho : output.read ≠ Γ.start) :
    (splitPairMachine left right).step ⟨SplitPhase.second false, input, work, output⟩ =
      some ⟨SplitPhase.suffix, input.move Dir3.right, work, output⟩ := by
  have hw' := fun i => TM.transitionTape_eq_self (hw i)
  have ho' := TM.transitionTape_eq_self ho
  unfold TM.transitionTape at hw' ho'
  simp [TM.step, splitPairMachine, hi, Γ.ofBool]
  exact ⟨funext hw', ho'⟩

private theorem split_suffix {n : ℕ} {left right : Fin n}
    (input : Tape) (work : Fin n → Tape) (output : Tape) (bit : Bool)
    (hi : input.read = Γ.ofBool bit)
    (hw : ∀ i, (work i).read ≠ Γ.start) (ho : output.read ≠ Γ.start) :
    (splitPairMachine left right).step ⟨SplitPhase.suffix, input, work, output⟩ =
      some ⟨SplitPhase.suffix, input.move Dir3.right, writeBit work right bit, output⟩ := by
  have hw' := fun i => TM.transitionTape_eq_self (hw i)
  have ho' := TM.transitionTape_eq_self ho
  unfold TM.transitionTape at hw' ho'
  cases bit <;> simp [TM.step, splitPairMachine, hi, Γ.ofBool, Γw.ofBool]
  all_goals
    refine ⟨?_, ho'⟩
    funext i
    by_cases h : i = right
    · rw [ite_eq_left h, ite_eq_left h, writeBit, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, writeBit, ite_eq_right h]
      exact hw' i

private theorem split_end {n : ℕ} {left right : Fin n}
    (input : Tape) (work : Fin n → Tape) (output : Tape)
    (hi : input.read = Γ.blank) (hw : ∀ i, (work i).read ≠ Γ.start) (ho : output.read ≠ Γ.start) :
    (splitPairMachine left right).step ⟨SplitPhase.suffix, input, work, output⟩ =
      some ⟨SplitPhase.done, input, work, output⟩ := by
  have hw' := fun i => TM.transitionTape_eq_self (hw i)
  have ho' := TM.transitionTape_eq_self ho
  unfold TM.transitionTape at hw' ho'
  have hi' : TM.transitionInput input = input := TM.transitionInput_eq_self (by rw [hi]; decide)
  unfold TM.transitionInput at hi'
  rw [hi] at hi'
  simp [TM.step, splitPairMachine, hi, TM.allReadBack]
  exact ⟨hi', funext hw', ho'⟩

private theorem hasPrefix_read_blank {t : Tape} {bits : List Bool} (h : t.HasBinaryPrefix bits) :
    t.read = Γ.blank := by
  change t.cells t.head = Γ.blank
  rw [h.1]
  exact h.2.2 _ le_rfl

private theorem writeBit_prefix {n : ℕ} (work : Fin n → Tape) (index : Fin n)
    (bit : Bool) {bits : List Bool} (ht : (work index).HasBinaryPrefix bits) :
    (writeBit work index bit index).HasBinaryPrefix (bits ++ [bit]) := by
  rw [writeBit, ite_eq_left rfl]
  exact Tape.hasBinaryPrefix_write_bit bit ht

private theorem writeBit_parked {n : ℕ} (work : Fin n → Tape) (index : Fin n) (bit : Bool)
    (hw : ∀ i, (work i).read ≠ Γ.start) {bits : List Bool}
    (ht : (work index).HasBinaryPrefix bits) :
    ∀ i, (writeBit work index bit i).read ≠ Γ.start := by
  intro i
  by_cases h : i = index
  · subst i
    rw [hasPrefix_read_blank (writeBit_prefix work index bit ht)]
    decide
  · rw [writeBit, ite_eq_right h]
    exact hw i

private theorem split_prefix_run {n : ℕ} (left right : Fin n)
    (before remaining suffix : List Bool) (input : Tape) (work : Fin n → Tape) (output : Tape)
    (hi : unread input (pair remaining suffix))
    (hw : ∀ i, (work i).read ≠ Γ.start) (ho : output.read ≠ Γ.start)
    (hp : (work left).HasBinaryPrefix before) :
    ∃ d, (splitPairMachine left right).reachesIn (2 * remaining.length)
      ⟨SplitPhase.first, input, work, output⟩ d ∧
      d.state = SplitPhase.first ∧ unread d.input (pair [] suffix) ∧
      (d.work left).HasBinaryPrefix (before ++ remaining) ∧
      (∀ i, i ≠ left → d.work i = work i) ∧ d.output = output := by
  induction remaining generalizing before input work with
  | nil => exact ⟨_, .zero, rfl, hi, by simpa only [List.append_nil] using hp, fun _ _ => rfl, rfl⟩
  | cons bit tail ih =>
    rw [pair_cons_eq] at hi
    obtain ⟨hr, htail⟩ := unread_cons hi
    obtain ⟨hr', htail'⟩ := unread_cons htail
    have ha := split_first (left := left) (right := right) input work output bit hr hw ho
    have hb := split_double (left := left) (right := right)
      (input.move Dir3.right) work output bit hr' hw ho
    let work' := writeBit work left bit
    obtain ⟨d, hd, hs, hu, hleft, hframe, hout⟩ :=
      ih (before ++ [bit]) ((input.move Dir3.right).move Dir3.right) work' htail'
        (writeBit_parked work left bit hw hp) (writeBit_prefix work left bit hp)
    have hrun := TM.reachesIn.step ha (TM.reachesIn.step hb hd)
    refine ⟨d, ?_, hs, hu, ?_, ?_, hout⟩
    · simpa only [List.length_cons, Nat.mul_succ, Nat.add_assoc] using hrun
    · simpa only [List.append_assoc, List.singleton_append] using hleft
    · intro i h
      exact (hframe i h).trans (ite_eq_right h)

private theorem split_suffix_run {n : ℕ} (left right : Fin n)
    (before remaining : List Bool) (input : Tape) (work : Fin n → Tape) (output : Tape)
    (hi : unread input remaining) (hw : ∀ i, (work i).read ≠ Γ.start) (ho : output.read ≠ Γ.start)
    (hp : (work right).HasBinaryPrefix before) :
    ∃ d, (splitPairMachine left right).reachesIn (remaining.length + 1)
      ⟨SplitPhase.suffix, input, work, output⟩ d ∧
      (splitPairMachine left right).halted d ∧
      (d.work right).HasBinaryPrefix (before ++ remaining) ∧
      (∀ i, i ≠ right → d.work i = work i) ∧ d.input.read = Γ.blank ∧ d.output = output := by
  induction remaining generalizing before input work with
  | nil =>
    exact ⟨_, .step (split_end input work output (unread_nil hi) hw ho) .zero, rfl,
      by simpa only [List.append_nil] using hp, fun _ _ => rfl, unread_nil hi, rfl⟩
  | cons bit tail ih =>
    obtain ⟨hr, htail⟩ := unread_cons hi
    have hs := split_suffix (left := left) (right := right) input work output bit hr hw ho
    let work' := writeBit work right bit
    obtain ⟨d, hd, hhalt, hright, hframe, hblank, hout⟩ :=
      ih (before ++ [bit]) (input.move Dir3.right) work' htail
        (writeBit_parked work right bit hw hp) (writeBit_prefix work right bit hp)
    refine ⟨d, .step hs hd, hhalt, ?_, ?_, hblank, hout⟩
    · simpa only [List.append_assoc, List.singleton_append] using hright
    · intro i h
      exact (hframe i h).trans (ite_eq_right h)

/-- A paired word on the parked input is decoded in one pass. The two
destination tapes end at their first blank, and all other tapes are fixed. -/
theorem splitPairMachine_run {n : ℕ} (left right : Fin n) (hne : left ≠ right)
    (x a : List Bool) (work : Fin n → Tape) (output : Tape)
    (hw : ∀ i, (work i).read ≠ Γ.start) (ho : output.read ≠ Γ.start)
    (hleft : (work left).HasBinaryPrefix []) (hright : (work right).HasBinaryPrefix []) :
    ∃ d, (splitPairMachine left right).reachesIn (2 * x.length + 2 + a.length + 1)
      ⟨(splitPairMachine left right).qstart,
        (Tape.init ((pair x a).map Γ.ofBool)).move Dir3.right, work, output⟩ d ∧
      (splitPairMachine left right).halted d ∧ (d.work left).HasBinaryPrefix x ∧
      (d.work right).HasBinaryPrefix a ∧
      (∀ i, i ≠ left → i ≠ right → d.work i = work i) ∧ d.input.read = Γ.blank ∧
        d.output = output := by
  obtain ⟨c, hc, hstate, hinput, hfirst, hframe, hout⟩ :=
    split_prefix_run left right [] x a _ work output (unread_init _) hw ho hleft
  have hin : unread c.input (false :: true :: a) := hinput
  obtain ⟨hread, htail⟩ := unread_cons hin
  obtain ⟨hread', htail'⟩ := unread_cons htail
  have hwork (i : Fin n) : (c.work i).read ≠ Γ.start := by
    by_cases h : i = left
    · subst i
      rw [hasPrefix_read_blank hfirst]
      decide
    · rw [hframe i h]
      exact hw i
  let mid : Cfg n (splitPairMachine left right).Q :=
    ⟨SplitPhase.suffix, (c.input.move Dir3.right).move Dir3.right, c.work, output⟩
  have hd : (splitPairMachine left right).reachesIn 2 c mid := by
    have ha := split_first (left := left) (right := right)
      c.input c.work output false hread hwork ho
    have hb := split_delimiter (left := left) (right := right) (c.input.move Dir3.right)
      c.work output hread' hwork ho
    have he : c = ⟨SplitPhase.first, c.input, c.work, output⟩ :=
      Cfg.ext hstate rfl rfl hout
    exact he.symm ▸ (.step ha (.step hb .zero))
  have hp : (c.work right).HasBinaryPrefix [] := by rwa [hframe right hne.symm]
  obtain ⟨d, hr, hhalt, hs, hframe', hb, hfout⟩ :=
    split_suffix_run left right [] a mid.input c.work output htail' hwork ho hp
  refine ⟨d, ?_, hhalt, ?_, by simpa only [List.nil_append] using hs, ?_, hb, hfout⟩
  · have hrun := (splitPairMachine left right).reachesIn_trans
      ((splitPairMachine left right).reachesIn_trans hc hd) hr
    change (splitPairMachine left right).reachesIn _
      ⟨SplitPhase.first, _, work, output⟩ d
    simpa only [Nat.add_assoc] using hrun
  · rw [hframe' left hne]
    simpa only [List.nil_append] using hfirst
  · exact fun i hl hr => (hframe' i hr).trans (hframe i hl)

end RelativizedClasses
