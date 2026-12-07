import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandDir
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandBits

/-! # Candidate bank: the arm program of one slot

Slot `s = 16 g + pt`, `pt = 5 p + i`. The parameters of a root group are clamped so that every
step hypothesis holds on every slot; the valid gate masks the slots outside the layout. -/

namespace RelativizedClasses

open Complexity

/-! ## Slot parameters -/

/-- The exponent index of a root group (clamped). -/
def slotE (q d r c s : ℕ) : ℕ := min ((s / 16 - 1) / 2 ^ q) (r + c + d + 1)

/-- The degree index of a root group (clamped). -/
def slotJIdx (q d s : ℕ) : ℕ := min ((s / 16 - 1) % 2 ^ q) (d - 1)

/-- The quotient degree of a root group. -/
def slotJ (q d s : ℕ) : ℕ := d - 1 - slotJIdx q d s

/-- The positive part of the exponent. -/
def slotEp (q d r c s : ℕ) : ℕ := slotE q d r c s - (c + d)

/-- The negative part of the exponent. -/
def slotEm (q d r c s : ℕ) : ℕ := (c + d) - slotE q d r c s

/-- The mean group. -/
def SlotMean (s : ℕ) : Prop := s / 16 = 0

/-- Decide whether a candidate slot holds a mean. -/
instance (s : ℕ) : Decidable (SlotMean s) := inferInstanceAs (Decidable (_ = _))

/-- The slot is part of the layout. -/
def SlotStatic (q d r c s : ℕ) : Prop :=
  s % 16 < 15 ∧ (s / 16 = 0 ∨ ((s / 16 - 1) / 2 ^ q < r + c + d + 2 ∧ (s / 16 - 1) % 2 ^ q < d))

/-- Decide the static validity condition of a candidate slot. -/
instance (q d r c s : ℕ) : Decidable (SlotStatic q d r c s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The sign of the offset: `t`, `t + o`, `t - o`. -/
def slotSigma (s : ℕ) : Src :=
  if s % 16 / 5 = 0 then .shl 0 0 else if s % 16 / 5 = 1 then .shl 1 0 else .negPow 0

/-- The grid shift `2 i - 4`. -/
def slotOff (s : ℕ) : Src :=
  if s % 16 % 5 < 2 then .negPow (2 - s % 16 % 5) else .shl (s % 16 % 5 - 2) 1

/-- The lower clamp `⌊-2 ^ (r + c) / 2⌋`. -/
def slotLo (r c : ℕ) : Src := .negPow (r + c - 1)

/-- The upper clamp `⌊2 ^ (r + c) / 2⌋`. -/
def slotHi (r c : ℕ) : Src := .shl (min 1 (r + c)) (r + c - 1)

/-- The floor numerator: the mean or the root point. -/
def slotNum (s : ℕ) : Src := if SlotMean s then .reg 20 else .reg 18

/-- The floor denominator. -/
def slotDen (s : ℕ) : Src := if SlotMean s then .reg 21 else .reg 19

/-! ## Gates -/

/-- Both degree flags. -/
def gateBoth (q b : ℕ) : AddressedGate :=
  if b = 0 then .conj (recordWidth q) (recordWidth q + 3 * 2 ^ q) else .constant false

/-- The valid bit. -/
def gateValid (q d r c s b : ℕ) : AddressedGate :=
  if b = 0 then
    (if SlotStatic q d r c s then (if SlotMean s then .constant true else .copy (recordWidth
      q + 6 * 2 ^ q))
      else .constant false)
  else .constant false

/-- The output word, masked by the valid bit. -/
def gateOut (q b : ℕ) : AddressedGate :=
  .conj (recordWidth q + 45 * 2 ^ q) (recordWidth q + 44 * 2 ^ q + b)

/-! ## The program -/

/-- The instructions, as functions of `q d r c s`. -/
def candInstrs : List (ℕ → ℕ → ℕ → ℕ → ℕ → Instr) :=
  [fun q d r c s => .root d (slotJ q d s) (slotEp q d r c s) (slotEm q d r c s),
   fun q _ _ _ _ => .gate (gateBoth q),
   fun _ _ _ _ _ => .bin .mul (.reg 1) (.reg 5),
   fun _ _ _ _ _ => .bin .mul (.reg 4) (.reg 2),
   fun _ _ _ _ _ => .bin .sub (.reg 7) (.reg 8),
   fun _ _ _ _ _ => .bin .mul (.reg 2) (.reg 5),
   fun _ _ _ _ _ => .bin .mul (.reg 10) (.reg 10),
   fun _ _ _ _ _ => .bin .mul (.reg 9) (.reg 10),
   fun q d r c s => .bin .mul (.reg 12) (.shl 1 (slotEm q d r c s)),
   fun q d r c s => .bin .mul (.reg 11) (.shl d (slotEp q d r c s)),
   fun _ _ _ _ s => .bin .mul (.reg 14) (slotSigma s),
   fun _ _ _ _ _ => .bin .add (.reg 13) (.reg 15),
   fun q d r c s => .bin .mul (.reg 11) (.shl 1 (slotEm q d r c s + 1)),
   fun _ _ _ _ _ => .mux (.bit0 6) (.reg 16) (.shl 0 0),
   fun _ _ _ _ _ => .mux (.bit0 6) (.reg 17) (.shl 1 0),
   fun _ d _ _ _ => .bin .sub (.shl 0 0) (.base (d - 1)),
   fun _ d _ _ _ => .bin .mul .baseDen (.shl d 1),
   fun q _ _ c s => .floor (candFloorWidth q) c (slotNum s) (slotDen s),
   fun _ _ r c _ => .bin .sub (.reg 22) (slotLo r c),
   fun _ _ r c _ => .mux (.top 23) (slotLo r c) (.reg 22),
   fun _ _ r c _ => .bin .sub (slotHi r c) (.reg 24),
   fun _ _ r c _ => .mux (.top 25) (slotHi r c) (.reg 24),
   fun _ _ _ _ _ => .bin .add (.reg 26) (.reg 26),
   fun _ _ _ _ s => .bin .add (.reg 27) (slotOff s),
   fun _ _ _ _ _ => .bin .add (.reg 28) (.shl 1 0),
   fun _ _ _ _ _ => .bin .add (.reg 28) (.negPow 0),
   fun _ _ _ _ _ => .bin .add (.reg 28) (.negPow 1),
   fun _ d _ c _ => .eval d c (.reg 28),
   fun _ d _ c _ => .eval d c (.reg 29),
   fun _ d _ c _ => .eval d c (.reg 30),
   fun _ _ _ _ _ => .bin .mul (.reg 32) (.reg 33),
   fun _ _ _ _ _ => .bin .mul (.reg 32) (.reg 34),
   fun _ _ _ _ _ => .nz (.reg 32),
   fun _ _ _ _ _ => .nz (.reg 35),
   fun _ _ _ _ _ => .nz (.reg 36),
   fun _ _ _ _ _ => .mux (.top 36) (.reg 29) (.reg 28),
   fun _ _ _ _ _ => .mux (.bit0 39) (.reg 40) (.reg 29),
   fun _ _ _ _ _ => .mux (.top 35) (.reg 30) (.reg 41),
   fun _ _ _ _ _ => .mux (.bit0 38) (.reg 42) (.reg 30),
   fun _ _ _ _ _ => .mux (.bit0 37) (.reg 43) (.reg 31),
   fun q d r c s => .gate (gateValid q d r c s),
   fun q _ _ _ _ => .gate (gateOut q)]

/-- The program of slot `s`. -/
def candProg (q d r c s : ℕ) : List Instr := candInstrs.map fun f => f q d r c s

/-- The arm of slot `s`: the record, then 47 registers. -/
def candArm (q d r c s : ℕ) : LayerSchedule :=
  runProg q (candProg q d r c s) (bitSource (recordWidth q)) 0

/-! ## Directory and depth of the arm -/

/-- A constant natural has a binary directory at every shape. -/
theorem candCst (n : ℕ) : DirectoryNat (fun _ => n) := DirectoryNat.constant n

section Dir

variable {q d r c s : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat d) (hr : DirectoryNat r)
  (hc : DirectoryNat c) (hs : DirectoryNat s)
include hq hd hr hc hs

/-- The slot's dyadic shift exponent is addressable from its index and shape. -/
theorem slotE_dir : DirectoryNat (fun x => slotE (q x) (d x) (r x) (c x) (s x)) :=
  (((hs.div (candCst 16)).sub (candCst 1)).div (DirectoryNat.twoPow hq)).min (((hr.add hc).add
    hd).add (candCst 1))

omit hr hc in
/-- The quotient-row index of a slot has a binary directory. -/
theorem slotJ_dir : DirectoryNat (fun x => slotJ (q x) (d x) (s x)) :=
  (hd.sub (candCst 1)).sub ((((hs.div (candCst 16)).sub (candCst 1)).mod (DirectoryNat.twoPow
    hq)).min (hd.sub (candCst 1)))

/-- The positive part of the slot's shift exponent has a binary directory. -/
theorem slotEp_dir : DirectoryNat (fun x => slotEp (q x) (d x) (r x) (c x) (s x)) :=
  (slotE_dir hq hd hr hc hs).sub (hc.add hd)

/-- The negative part of the slot's shift exponent has a binary directory. -/
theorem slotEm_dir : DirectoryNat (fun x => slotEm (q x) (d x) (r x) (c x) (s x)) :=
  (hc.add hd).sub (slotE_dir hq hd hr hc hs)

omit hq hd hr hc in
/-- Testing whether the index belongs to the mean block takes polynomial time. -/
theorem slotMean_fp : FPPred (fun x => SlotMean (s x)) := (hs.div (candCst 16)).eq (candCst 0)

/-- The slot's static validity test takes polynomial time in the shape word. -/
theorem slotStatic_fp : FPPred (fun x => SlotStatic (q x) (d x) (r x) (c x) (s x)) := by
  let gg := (hs.div (candCst 16)).sub (candCst 1)
  let n := DirectoryNat.twoPow hq
  exact ((hs.mod (candCst 16)).lt (candCst 15)).and (((hs.div (candCst 16)).eq (candCst 0)).or
    (((gg.div n).lt (((hr.add hc).add hd).add (candCst 2))).and ((gg.mod n).lt hd)))

end Dir

section SrcFamilies

variable {q : List Bool → ℕ} (hq : UnaryFn q)

/-- The signed displacement multiplier has a uniform source directory. -/
theorem slotSigma_dir {s : List Bool → ℕ} (hs : DirectoryNat s) : SrcDir q (fun x => slotSigma
    (s x)) := by
  have p := (hs.mod (candCst 16)).div (candCst 5)
  intro shape wire hsh hw
  exact SrcDir.ite (q := q) (p := fun x => s x % 16 / 5 = 0) (S1 := fun _ => Src.shl 0 0)
    (S2 := fun x => if s x % 16 / 5 = 1 then Src.shl 1 0 else Src.negPow 0)
    (p.eq (candCst 0)) (SrcDir.shl (candCst 0) (candCst 0))
    (SrcDir.ite (p := fun x => s x % 16 / 5 = 1) (S1 := fun _ => Src.shl 1 0) (S2 := fun _ =>
      Src.negPow 0)
      (p.eq (candCst 1)) (SrcDir.shl (candCst 1) (candCst 0)) (SrcDir.negPow (candCst 0))) hsh hw

/-- The grid offset attached to a candidate slot has a uniform source directory. -/
theorem slotOff_dir {s : List Bool → ℕ} (hs : DirectoryNat s) : SrcDir q (fun x => slotOff
    (s x)) := by
  have i := (hs.mod (candCst 16)).mod (candCst 5)
  intro shape wire hsh hw
  exact SrcDir.ite (q := q) (p := fun x => s x % 16 % 5 < 2)
    (S1 := fun x => Src.negPow (2 - s x % 16 % 5)) (S2 := fun x => Src.shl (s x % 16 % 5 - 2) 1)
    (i.lt (candCst 2)) (SrcDir.negPow ((candCst 2).sub i)) (SrcDir.shl (i.sub (candCst 2))
      (candCst 1)) hsh hw

/-- The lower grid endpoint has a uniform source directory from the radius and clearance. -/
theorem slotLo_dir {r c : List Bool → ℕ} (hr : DirectoryNat r) (hc : DirectoryNat c) :
    SrcDir q (fun x => slotLo (r x) (c x)) := by
  intro shape wire hsh hw
  exact SrcDir.negPow (q := q) ((hr.add hc).sub (candCst 1)) hsh hw

/-- The upper grid endpoint has a uniform source directory from the radius and clearance. -/
theorem slotHi_dir {r c : List Bool → ℕ} (hr : DirectoryNat r) (hc : DirectoryNat c) :
    SrcDir q (fun x => slotHi (r x) (c x)) := by
  intro shape wire hsh hw
  exact SrcDir.shl (q := q) ((candCst 1).min (hr.add hc)) ((hr.add hc).sub (candCst 1)) hsh hw

include hq in
/-- The slot's numerator constant has a uniform source directory. -/
theorem slotNum_dir {s : List Bool → ℕ} (hs : DirectoryNat s) : SrcDir q (fun x => slotNum
    (s x)) := by
  intro shape wire hsh hw
  exact SrcDir.ite (q := q) (p := fun x => s x / 16 = 0) (S1 := fun _ => Src.reg 20)
    (S2 := fun _ => Src.reg 18) ((hs.div (candCst 16)).eq (candCst 0))
    (SrcDir.reg hq (candCst 20)) (SrcDir.reg hq (candCst 18)) hsh hw

include hq in
/-- The slot's denominator constant has a uniform source directory. -/
theorem slotDen_dir {s : List Bool → ℕ} (hs : DirectoryNat s) : SrcDir q (fun x => slotDen
    (s x)) := by
  intro shape wire hsh hw
  exact SrcDir.ite (q := q) (p := fun x => s x / 16 = 0) (S1 := fun _ => Src.reg 21)
    (S2 := fun _ => Src.reg 19) ((hs.div (candCst 16)).eq (candCst 0))
    (SrcDir.reg hq (candCst 21)) (SrcDir.reg hq (candCst 19)) hsh hw

include hq in
/-- The gate combining both comparison flags has a uniform router. -/
theorem gateBoth_dir : DirectoryRouter (fun shape _ wire => gateBoth (q shape) wire) := by
  intro shape layer wire hs _ hw
  let n := DirectoryNat.twoPow (hq.comp hs)
  let L := selRecordWidth_dir (hq.comp hs)
  exact .equal (.branch (hw.eq (candCst 0)) (.conj L (L.add ((candCst 3).mul n)))
    (DirectoryGate.constant false))
    fun x => rfl

include hq in
/-- The gate selecting the final candidate word has a uniform router. -/
theorem gateOut_dir : DirectoryRouter (fun shape _ wire => gateOut (q shape) wire) := by
  intro shape layer wire hs _ hw
  let n := DirectoryNat.twoPow (hq.comp hs)
  let L := selRecordWidth_dir (hq.comp hs)
  exact .conj (L.add ((candCst 45).mul n)) ((L.add ((candCst 44).mul n)).add hw)

include hq in
/-- The static slot fields determine a uniform router for the validity gate. -/
theorem gateValid_dir {d r c s : List Bool → ℕ} (hd : DirectoryNat d) (hr : DirectoryNat r)
    (hc : DirectoryNat c) (hs : DirectoryNat s) :
    DirectoryRouter (fun shape _ wire => gateValid (q shape) (d shape) (r shape) (c shape)
      (s shape) wire) := by
  intro shape layer wire hsh _ hw
  let n := DirectoryNat.twoPow (hq.comp hsh)
  let L := selRecordWidth_dir (hq.comp hsh)
  have hst := slotStatic_fp hq hd hr hc hs
  have hm := slotMean_fp hs
  exact .equal (.branch (hw.eq (candCst 0)) (.branch (hst.comp hsh) (.branch (hm.comp hsh)
    (DirectoryGate.constant true) (.copy (L.add ((candCst 6).mul n)))) (DirectoryGate.constant
      false))
    (DirectoryGate.constant false)) fun x => rfl

end SrcFamilies

section Arm

variable {q d r c s : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat d) (hr : DirectoryNat r)
  (hc : DirectoryNat c) (hs : DirectoryNat s)
include hq hd hr hc hs

/-- Each instruction of the candidate program has uniform routing and unary-computable depth. -/
theorem candInstrs_good : ∀ f ∈ candInstrs,
    IGood q (fun x => f (q x) (d x) (r x) (c x) (s x)) := by
  have reg : ∀ i : ℕ, SrcDir q (fun _ => Src.reg i) := fun i => SrcDir.reg hq (candCst i)
  have Ep := slotEp_dir hq hd hr hc hs
  have Em := slotEm_dir hq hd hr hc hs
  have shl00 : SrcDir q (fun _ => .shl 0 0) := SrcDir.shl (candCst 0) (candCst 0)
  have shl10 : SrcDir q (fun _ => .shl 1 0) := SrcDir.shl (candCst 1) (candCst 0)
  have lo : SrcDir q (fun x => slotLo (r x) (c x)) := slotLo_dir hr hc
  have hi : SrcDir q (fun x => slotHi (r x) (c x)) := slotHi_dir hr hc
  intro f hf
  simp only [candInstrs, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact IGood.root hq hd (slotJ_dir hq hd hs) Ep Em
  · exact IGood.gate hq (gateBoth_dir hq)
  · exact IGood.bin hq .mul (reg 1) (reg 5)
  · exact IGood.bin hq .mul (reg 4) (reg 2)
  · exact IGood.bin hq .sub (reg 7) (reg 8)
  · exact IGood.bin hq .mul (reg 2) (reg 5)
  · exact IGood.bin hq .mul (reg 10) (reg 10)
  · exact IGood.bin hq .mul (reg 9) (reg 10)
  · exact IGood.bin hq .mul (reg 12) (SrcDir.shl (candCst 1) Em)
  · exact IGood.bin hq .mul (reg 11) (SrcDir.shl hd Ep)
  · exact IGood.bin hq .mul (reg 14) (slotSigma_dir hs)
  · exact IGood.bin hq .add (reg 13) (reg 15)
  · exact IGood.bin hq .mul (reg 11) (SrcDir.shl (candCst 1) (Em.add (candCst 1)))
  · exact IGood.mux hq (FlagDir.bit0 hq 6) (reg 16) shl00
  · exact IGood.mux hq (FlagDir.bit0 hq 6) (reg 17) shl10
  · exact IGood.bin hq .sub shl00 (SrcDir.base hq (hd.sub (candCst 1)))
  · exact IGood.bin hq .mul (SrcDir.baseDen hq) (SrcDir.shl hd (candCst 1))
  · exact IGood.floor hq ((DirectoryNat.twoPow ((hq.div (UnaryFn.const 2)).sub (UnaryFn.const
      2))).congr
      fun _ => rfl) hc (slotNum_dir hq hs) (slotDen_dir hq hs)
  · exact IGood.bin hq .sub (reg 22) lo
  · exact IGood.mux hq (FlagDir.top hq 23) lo (reg 22)
  · exact IGood.bin hq .sub hi (reg 24)
  · exact IGood.mux hq (FlagDir.top hq 25) hi (reg 24)
  · exact IGood.bin hq .add (reg 26) (reg 26)
  · exact IGood.bin hq .add (reg 27) (slotOff_dir hs)
  · exact IGood.bin hq .add (reg 28) shl10
  · exact IGood.bin hq .add (reg 28) (SrcDir.negPow (candCst 0))
  · exact IGood.bin hq .add (reg 28) (SrcDir.negPow (candCst 1))
  · exact IGood.eval hq hd hc (reg 28)
  · exact IGood.eval hq hd hc (reg 29)
  · exact IGood.eval hq hd hc (reg 30)
  · exact IGood.bin hq .mul (reg 32) (reg 33)
  · exact IGood.bin hq .mul (reg 32) (reg 34)
  · exact IGood.nz hq (reg 32)
  · exact IGood.nz hq (reg 35)
  · exact IGood.nz hq (reg 36)
  · exact IGood.mux hq (FlagDir.top hq 36) (reg 29) (reg 28)
  · exact IGood.mux hq (FlagDir.bit0 hq 39) (reg 40) (reg 29)
  · exact IGood.mux hq (FlagDir.top hq 35) (reg 30) (reg 41)
  · exact IGood.mux hq (FlagDir.bit0 hq 38) (reg 42) (reg 30)
  · exact IGood.mux hq (FlagDir.bit0 hq 37) (reg 43) (reg 31)
  · exact IGood.gate hq (gateValid_dir hq hd hr hc hs)
  · exact IGood.gate hq (gateOut_dir hq)

omit hq hd hr hc hs in
private theorem candProg_map (x : List Bool) :
    candProg (q x) (d x) (r x) (c x) (s x) =
      (candInstrs.map fun f => fun x => f (q x) (d x) (r x) (c x) (s x)).map (fun g => g x) := by
  rw [List.map_map]
  rfl

/-- A candidate arm has a uniform directory from its shape and slot index. -/
theorem candArm_directory : LayerDirectory (fun x => candArm (q x) (d x) (r x) (c x) (s x)) := by
  have e : (fun x => candArm (q x) (d x) (r x) (c x) (s x)) = fun x =>
      runProg (q x) ((candInstrs.map fun f => fun x => f (q x) (d x) (r x) (c x) (s x)).map
        (fun g => g x))
        (bitSource (recordWidth (q x))) ((fun _ => 0) x) := by
    funext x
    unfold candArm
    rw [candProg_map x]
  rw [e]
  refine runProg_directory hq _ ?_ (LayerDirectory.source (selRecordWidth_dir hq)) (candCst 0)
  intro g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  exact candInstrs_good hq hd hr hc hs f hf

/-- Each candidate arm has unary-computable depth. -/
theorem candArm_depth : UnaryFn (fun x => (candArm (q x) (d x) (r x) (c x) (s x)).depth) := by
  have e : ∀ x, (runProg (q x) ((candInstrs.map fun f => fun x => f (q x) (d x) (r x) (c x)
    (s x)).map
      (fun g => g x)) (bitSource (recordWidth (q x))) ((fun _ => 0) x)).depth =
      (candArm (q x) (d x) (r x) (c x) (s x)).depth := by
    intro x
    unfold candArm
    rw [candProg_map x]
  refine (runProg_depth_unary _ ?_ (UnaryFn.const 0) (fun _ => 0)).of_eq e
  intro g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  exact candInstrs_good hq hd hr hc hs f hf

end Arm

end RelativizedClasses
