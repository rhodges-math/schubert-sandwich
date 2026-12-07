import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterDiscipline
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-! # Copy two delimited fields from the read-only input -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- The remaining delimiters and the first bit of the code pair, if read. -/
abbrev PairPrefixState := Fin 3 × Option Bool

private def PairPrefixState.readBit (state : PairPrefixState) (bit : Bool) : PairPrefixState :=
  match state.2 with
  | none => (state.1, some bit)
  | some first => (if !first && bit then state.1 - 1 else state.1, none)

/-- Copy only the first two fields, ending immediately after the second delimiter. -/
abbrev copyPairPrefixTM {n : ℕ} (dst : Fin n) : TM n where
  Q := PairPrefixState
  qstart := (2, none)
  qhalt := (0, none)
  δ := fun state input work output =>
    if input = Γ.zero ∨ input = Γ.one then
      let bit := input = Γ.one
      (state.readBit (decide bit),
        fun i => if i = dst then readBackWrite input else readBackWrite (work i),
        readBackWrite output, .right,
        fun i => if i = dst then .right else idleDir (work i), idleDir output)
    else allIdle (0, none) input work output
  δ_right_of_start := by
    intro state input work output
    dsimp only
    split
    · refine ⟨fun _ => rfl, ?_, idleDir_right_of_start⟩
      intro i hi
      change (if i = dst then Dir3.right else idleDir (work i)) = Dir3.right
      split
      · rfl
      · exact idleDir_right_of_start hi
    · exact rightOfStart_allIdle _ _ _

private def copyPairBitCfg {n : ℕ} (dst : Fin n) (bit : Bool) (c : Cfg n PairPrefixState) :
    Cfg n PairPrefixState :=
  ⟨c.state.readBit bit, c.input.move .right,
    fun i => if i = dst then (c.work i).writeAndMove (Γ.ofBool bit) .right else c.work i,
    c.output⟩

/-- A pass over a binary symbol changes only the read head and destination tape. -/
private theorem copyPairPrefix_step {n : ℕ} (dst : Fin n) (bit : Bool) (c : Cfg n PairPrefixState)
    (active : c.state ≠ (0, none)) (read : c.input.read = Γ.ofBool bit)
    (parked : ∀ i ≠ dst, Parked (c.work i)) (out : Parked c.output) :
    (copyPairPrefixTM dst).step c = some (copyPairBitCfg dst bit c) := by
  have work (i : Fin n) (hi : i ≠ dst) :
      (c.work i).writeAndMove (readBackWrite (c.work i).read).toΓ
        (idleDir (c.work i).read) = c.work i :=
    transitionTape_eq_self (parked i hi).read_ne_start
  have outEq : c.output.writeAndMove (readBackWrite c.output.read).toΓ
      (idleDir c.output.read) = c.output :=
    transitionTape_eq_self out.read_ne_start
  cases bit <;>
    simp [TM.step, copyPairPrefixTM, active, read, Γ.ofBool, copyPairBitCfg]
  all_goals
    refine ⟨?_, outEq⟩
    funext i
    by_cases e : i = dst
    · simp [e, readBackWrite]
    · rw [ite_eq_right e, ite_eq_right e, ite_eq_right e]
      exact work i e

private def CopyPairBoundary {n : ℕ} (dst : Fin n) (raw consumed : List Bool)
    (state : PairPrefixState) (other : Fin n → Tape) (output : Tape) (c : Cfg n PairPrefixState) :
    Prop :=
  c.state = state ∧ c.input.cells = (registerWord raw).cells ∧
    c.input.head = consumed.length + 1 ∧ (c.work dst).HasBinaryPrefix consumed ∧
    (∀ i ≠ dst, c.work i = other i) ∧ c.output = output

private theorem copyPairPrefix_appendBit {n : ℕ} (dst : Fin n)
    (before after : List Bool) (bit : Bool) (state : PairPrefixState) (other : Fin n → Tape)
    (output : Tape) (c : Cfg n PairPrefixState) (active : state ≠ (0, none))
    (h : CopyPairBoundary dst (before ++ bit :: after) before state other output c)
    (parked : ∀ i ≠ dst, Parked (other i)) (out : Parked output) :
    ∃ next, (copyPairPrefixTM dst).step c = some next ∧
      CopyPairBoundary dst (before ++ bit :: after) (before ++ [bit]) (state.readBit bit)
        other output next := by
  obtain ⟨hs, cells, head, written, work, ho⟩ := h
  have i : before.length < (before ++ bit :: after).length := by simp
  have read : c.input.read = Γ.ofBool bit := by
    rw [Tape.read, head, cells]
    change (Tape.init ((before ++ bit :: after).map Γ.ofBool)).cells (before.length + 1) = _
    rw [Tape.init_ofBool_cells_lt _ _ i, List.getElem_append_right (by omega)]
    simp
  let next := copyPairBitCfg dst bit c
  refine ⟨next, copyPairPrefix_step dst bit c (hs.symm ▸ active) read
    (fun i hi => (work i hi).symm ▸ parked i hi) (ho.symm ▸ out), ?_⟩
  refine ⟨congrArg (fun s => s.readBit bit) hs, cells, ?_, ?_, ?_, ho⟩
  · simp [next, copyPairBitCfg, Tape.move, head, Nat.add_assoc]
  · simpa only [next, copyPairBitCfg, ite_true] using Tape.hasBinaryPrefix_write_bit bit written
  · intro i hi
    simpa only [next, copyPairBitCfg, ite_eq_right hi] using work i hi

private theorem copyPairPrefix_twoBits {n : ℕ} (dst : Fin n)
    (before after : List Bool) (first second : Bool) (count : Fin 3) (other : Fin n → Tape)
    (output : Tape) (c : Cfg n PairPrefixState) (positive : count ≠ 0)
    (h : CopyPairBoundary dst (before ++ first :: second :: after) before (count, none)
      other output c) (parked : ∀ i ≠ dst, Parked (other i)) (out : Parked output) :
    ∃ next, (copyPairPrefixTM dst).reachesIn 2 c next ∧
      CopyPairBoundary dst (before ++ first :: second :: after) (before ++ [first, second])
        (if !first && second then count - 1 else count, none) other output next := by
  obtain ⟨mid, step₁, hm⟩ := copyPairPrefix_appendBit dst before (second :: after) first
    (count, none) other output c (by simp [positive]) h parked out
  have input : before ++ first :: second :: after = (before ++ [first]) ++ second :: after := by
    rw [List.append_assoc]
    rfl
  rw [input] at hm
  obtain ⟨next, step₂, hn⟩ := copyPairPrefix_appendBit dst (before ++ [first]) after second
    (count, some first) other output mid (by simp) hm parked out
  exact ⟨next, .step step₁ (.step step₂ .zero), by
    simpa only [PairPrefixState.readBit, List.append_assoc, List.singleton_append] using hn⟩

private theorem copyPairPrefix_field {n : ℕ} (dst : Fin n)
    (word before after : List Bool) (count : Fin 3) (other : Fin n → Tape)
    (output : Tape) (c : Cfg n PairPrefixState) (positive : count ≠ 0)
    (h : CopyPairBoundary dst (before ++ delimit word ++ after) before (count, none)
      other output c) (parked : ∀ i ≠ dst, Parked (other i)) (out : Parked output) :
    ∃ next, (copyPairPrefixTM dst).reachesIn (delimit word).length c next ∧
      CopyPairBoundary dst (before ++ delimit word ++ after) (before ++ delimit word)
        (count - 1, none) other output next := by
  induction word generalizing before c with
  | nil =>
    simpa [delimit] using copyPairPrefix_twoBits dst before after false true count other output c
      positive (by simpa [delimit] using h) parked out
  | cons bit rest ih =>
    have layout : delimit (bit :: rest) = bit :: bit :: delimit rest := by rfl
    have input : before ++ delimit (bit :: rest) ++ after =
        before ++ bit :: bit :: (delimit rest ++ after) := by
      simp only [layout, List.cons_append, List.append_assoc]
    rw [input] at h
    obtain ⟨mid, steps₁, hm⟩ := copyPairPrefix_twoBits dst before (delimit rest ++ after)
      bit bit count other output c positive h parked out
    have bound : (if !bit && bit then count - 1 else count) = count := by cases bit <;> rfl
    rw [bound] at hm
    have same : before ++ bit :: bit :: (delimit rest ++ after) =
        (before ++ [bit, bit]) ++ delimit rest ++ after := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [same] at hm
    obtain ⟨finish, steps₂, hf⟩ := ih (before ++ [bit, bit]) mid hm
    have length : (delimit (bit :: rest)).length = 2 + (delimit rest).length := by
      simp only [layout, List.length_cons]
      omega
    refine ⟨finish, length.symm ▸ reachesIn_trans _ steps₁ steps₂, ?_⟩
    simpa only [layout, List.append_assoc, List.cons_append, List.nil_append] using hf

/-- Copy the rank and binary length fields, leaving the unread suffix on the input tape. -/
theorem copyPairPrefix_run {n : ℕ} (dst : Fin n) (rank len tail : List Bool)
    (other : Fin n → Tape) (output : Tape) (blank : other dst = parkedBlank)
    (parked : ∀ i ≠ dst, Parked (other i)) (out : Parked output) :
    let raw := pair rank (pair len tail)
    let fields := pair rank (pair len [])
    let c : Cfg n PairPrefixState := ⟨(2, none), registerWord raw, other, output⟩
    ∃ finish, (copyPairPrefixTM dst).reachesIn fields.length c finish ∧
      (copyPairPrefixTM dst).halted finish ∧
      finish.input.cells = (registerWord raw).cells ∧ finish.input.head = fields.length + 1 ∧
      (finish.work dst).HasBinaryPrefix fields ∧ (∀ i ≠ dst, finish.work i = other i) ∧
      finish.output = output := by
  intro raw fields c
  have start : CopyPairBoundary dst ([] ++ delimit rank ++ (delimit len ++ tail)) [] (2, none)
      other output c := by
    refine ⟨rfl, rfl, rfl, ?_, fun _ _ => rfl, rfl⟩
    rw [show c.work dst = other dst from rfl, blank]
    exact ⟨rfl, by simp, fun _ _ => rfl⟩
  obtain ⟨mid, first, hm⟩ := copyPairPrefix_field dst rank [] (delimit len ++ tail)
    2 other output c (by decide) start parked out
  change CopyPairBoundary dst (delimit rank ++ (delimit len ++ tail)) (delimit rank) (1, none)
    other output mid at hm
  rw [← List.append_assoc] at hm
  obtain ⟨finish, last, hf⟩ := copyPairPrefix_field dst len (delimit rank) tail 1
    other output mid (by decide) hm parked out
  have length : fields.length = (delimit rank).length + (delimit len).length := by
    simp [fields, pair]
  change CopyPairBoundary dst _ _ (0, none) _ _ _ at hf
  obtain ⟨halt, input, head, written, work, hout⟩ := hf
  refine ⟨finish, length.symm ▸ reachesIn_trans _ first last, halt, ?_, ?_, ?_, work, hout⟩
  · simpa only [raw, pair, List.append_assoc] using input
  · simpa only [fields, pair, List.append_nil] using head
  · simpa only [fields, pair, List.append_nil] using written

/-- The two-field scan preserves the untouched tapes and changes only two head positions. -/
def MachineTapes.copyPairExit {n : ℕ} (tapes : MachineTapes n) (dst : Fin n)
    (header : List Bool) : MachineTapes n :=
  { tapes.setWork dst ⟨header.length + 1, (registerWord header).cells⟩ with
    input := ⟨header.length + 1, tapes.input.cells⟩ }

/-- The prefix scan only allocates the two delimited header fields. -/
theorem copyPairPrefix_between {n : ℕ} (dst : Fin n) (tapes : MachineTapes n)
    (rank len tail : List Bool) (space : ℕ) (blank : tapes.work dst = parkedBlank)
    (parked : tapes.Parked) (markers : tapes.Markers)
    (input : tapes.input = registerWord (pair rank (pair len tail))) :
    let raw := pair rank (pair len tail)
    let header := pair rank (pair len [])
    (tapes.atState (copyPairPrefixTM dst).qstart).WithinDecisionSpace raw.length space →
    WorkspaceBetween (copyPairPrefixTM dst) tapes (tapes.copyPairExit dst header)
      raw.length (space + header.length) := by
  intro raw header fits
  obtain ⟨finish, reaches, stopped, cells, head, written, other, out⟩ :=
    copyPairPrefix_run dst rank len tail tapes.work tapes.output blank
      (fun i _ => parked.2.1 i) parked.2.2
  have entry : tapes.atState (copyPairPrefixTM dst).qstart =
      ⟨(2, none), registerWord raw, tapes.work, tapes.output⟩ :=
    Cfg.ext rfl input rfl rfl
  rw [← entry] at reaches
  have mark := startInvariant_reachesIn (copyPairPrefixTM dst) reaches markers.1 markers.2.1
    markers.2.2
  have eq : finish = (tapes.copyPairExit dst header).atState (copyPairPrefixTM dst).qhalt := by
    refine Cfg.ext stopped (Tape.ext head (cells.trans (congrArg Tape.cells input).symm)) ?_ out
    funext i
    by_cases same : i = dst
    · subst i
      change finish.work dst = (tapes.copyPairExit dst header).work dst
      rw [show (tapes.copyPairExit dst header).work dst =
        (tapes.setWork dst ⟨header.length + 1, (registerWord header).cells⟩).work dst from rfl,
        MachineTapes.setWork_at]
      exact Tape.ext written.1 (written.cells_eq_init (mark.2.1 dst).1)
    · exact (other i same).trans (MachineTapes.setWork_elsewhere tapes same _).symm
  rw [eq] at reaches
  exact WorkspaceBetween.of_timed fits reaches

end RelativizedClasses
