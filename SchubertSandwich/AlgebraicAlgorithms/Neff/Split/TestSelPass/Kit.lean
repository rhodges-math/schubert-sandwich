import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelSpec
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.ComposedDepth
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.BitTests

/-! # Tests selection, pass block: register stages and banks

`regStage s E t route E' gather` runs `t` on routed wires of `s` and outputs a register file of `E'`
bits: registers `i < E` are the outputs `i` of `s`, registers `E ≤ i < E'` are the wires
`gather (i - E)` of `t`. A bank is `u.replicate n` fed through `bankRoute u g`.
-/

namespace RelativizedClasses

open Complexity

/-- One register stage. -/
abbrev regStage (s : LayerSchedule) (E : ℕ) (t : LayerSchedule) (route : ℕ → AddressedGate)
    (E' : ℕ) (gather : ℕ → ℕ) : LayerSchedule :=
  (s.routeInto (t.carryAlong s.width) (t.carryRoute route AddressedGate.copy)).routeInto
    (bitSource E') (fun i => if i < E then .copy (t.width + i) else .copy (gather (i - E)))

private theorem regStage_read (s t : LayerSchedule) (E : ℕ) (route : ℕ → AddressedGate) (E' : ℕ)
    (gather : ℕ → ℕ) (input : Fin s.literalCount → Bool) {i : ℕ} (hi : i < E') :
    (regStage s E t route E' gather).contents input (regStage s E t route E' gather).depth i =
      (if i < E then AddressedGate.copy (t.width + i) else .copy (gather (i - E))).eval
        ((s.routeInto (t.carryAlong s.width) (t.carryRoute route AddressedGate.copy)).contents input
          (s.routeInto (t.carryAlong s.width) (t.carryRoute route AddressedGate.copy)).depth) := by
  rw [LayerSchedule.routeInto_contents]
  exact bitSource_contents _ ⟨i, hi⟩

/-- Old registers. -/
theorem regStage_old (s t : LayerSchedule) {E : ℕ} (route : ℕ → AddressedGate) {E' : ℕ}
    (gather : ℕ → ℕ) (input : Fin s.literalCount → Bool) (hE : E ≤ s.width) {i : ℕ}
    (hi : i < E) (hi' : i < E') :
    (regStage s E t route E' gather).contents input (regStage s E t route E' gather).depth i =
      s.contents input s.depth i := by
  rw [regStage_read s t E route E' gather input hi', ite_eq_left hi, AddressedGate.eval,
    LayerSchedule.routeCarryAlong_contents]
  have h := LayerSchedule.carryAlong_retained t
    (fun i => (route i.val).eval (s.contents input s.depth))
    (fun i => (AddressedGate.copy i.val).eval (s.contents input s.depth)) le_rfl
    (⟨i, by omega⟩ : Fin s.width)
  exact h

/-- New registers. -/
theorem regStage_new (s t : LayerSchedule) {E : ℕ} (route : ℕ → AddressedGate) {E' : ℕ}
    (gather : ℕ → ℕ) (input : Fin s.literalCount → Bool) {i : ℕ}
    (hi : E ≤ i) (hi' : i < E') (hg : gather (i - E) < t.width) :
    (regStage s E t route E' gather).contents input (regStage s E t route E' gather).depth i =
      t.contents (fun j => (route j.val).eval (s.contents input s.depth)) t.depth (gather
        (i - E)) := by
  rw [regStage_read s t E route E' gather input hi', ite_eq_right (by omega), AddressedGate.eval,
    LayerSchedule.routeCarryAlong_contents]
  exact LayerSchedule.carryAlong_core t _ _ hg

/-- The final register capacity covers the entire retained and appended output. -/
theorem regStage_width_ge (s t : LayerSchedule) (E : ℕ) (route : ℕ → AddressedGate) (E' : ℕ)
    (gather : ℕ → ℕ) : E' ≤ (regStage s E t route E' gather).width :=
  le_max_right _ _

/-- Directories for the two schedules and their routing give a directory for the register stage. -/
theorem regStageDirectory {s t : List Bool → LayerSchedule} (hs : LayerDirectory s)
    (ht : LayerDirectory t) {E E' : List Bool → ℕ} (hE : DirectoryNat E) (hE' : DirectoryNat E')
    {route : List Bool → ℕ → AddressedGate}
    (hroute : DirectoryRouter (fun shape _ wire => route shape wire))
    {gather : List Bool → ℕ → ℕ}
    (hgather : ∀ {shape : List Bool → List Bool} {f : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat f → DirectoryNat (fun x => gather (shape x) (f x))) :
    LayerDirectory (fun x => regStage (s x) (E x) (t x) (route x) (E' x) (gather x)) := by
  refine (LayerDirectory.routeCarryAlong hs ht hs.width hroute
    (fun _ _ hw => DirectoryGate.copy hw)).routeInto (LayerDirectory.source hE') ?_
  intro shape layer wire hshape _ hw
  exact DirectoryGate.branch (hw.lt (hE.comp hshape))
    (DirectoryGate.copy ((ht.width.comp hshape).add hw))
    (DirectoryGate.copy (hgather hshape (hw.sub (hE.comp hshape))))

/-- Unary depths of the previous and appended computations give unary depth of the register
stage. -/
theorem regStageDepth_unary {s t : List Bool → LayerSchedule}
    (hs : UnaryFn (fun x => (s x).depth)) (ht : UnaryFn (fun x => (t x).depth))
    (E E' : List Bool → ℕ) (route : List Bool → ℕ → AddressedGate) (gather : List Bool → ℕ → ℕ) :
    UnaryFn (fun x => (regStage (s x) (E x) (t x) (route x) (E' x) (gather x)).depth) :=
  (hs.add ((UnaryFn.const 1).add ht)).add ((UnaryFn.const 1).add (UnaryFn.const 0))

/-! ## Banks -/

/-- Feed block `wire / u.width`, literal `wire % u.width` of `u.replicate n` from `g block
literal`. -/
def bankRoute (u : LayerSchedule) (g : ℕ → ℕ → AddressedGate) (wire : ℕ) : AddressedGate :=
  if wire % u.width < u.literalCount then g (wire / u.width) (wire % u.width) else .constant false

/-- Read result `k` of block `b` from a dense index `x = b * R + k`. -/
def bankGather (width R x : ℕ) : ℕ := x / R * width + x % R

/-- Read a register from one copy of a replicated schedule using its routed operands. -/
theorem bank_contents (u : LayerSchedule) (n : ℕ) (g : ℕ → ℕ → AddressedGate) (read : ℕ → Bool)
    (inputs : Fin n → Fin u.literalCount → Bool)
    (hg : ∀ (b : Fin n) (j : Fin u.literalCount), (g b.val j.val).eval read = inputs b j)
    (b : Fin n) (k : Fin u.width) :
    (u.replicate n).contents (fun i => (bankRoute u g i.val).eval read) u.depth
        (b.val * u.width + k.val) = u.contents (inputs b) u.depth k.val := by
  have e : (fun i : Fin (n * u.width) => (bankRoute u g i.val).eval read) = u.packBlocks
    inputs := by
    funext i
    have hw : 0 < u.width := by
      by_contra hz
      have : u.width = 0 := by omega
      have := i.isLt
      simp_all
    have hb : i.val / u.width < n := by
      rw [Nat.div_lt_iff_lt_mul hw]
      exact i.isLt
    unfold bankRoute LayerSchedule.packBlocks
    by_cases h : i.val % u.width < u.literalCount
    · rw [ite_eq_left h, dite_eq_left h]
      exact hg ⟨i.val / u.width, hb⟩ ⟨i.val % u.width, h⟩
    · rw [ite_eq_right h, dite_eq_right h]
      rfl
  rw [e]
  exact LayerSchedule.replicate_contents u inputs u.depth b k

/-- Packed output addresses stay within the replicated source bank. -/
theorem bankGather_lt {n width R x : ℕ} (hx : x < n * R) (hR : R ≤ width) :
    bankGather width R x < n * width := by
  unfold bankGather
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · subst h; simp at hx
    · exact h
  have hb : x / R < n := (Nat.div_lt_iff_lt_mul hR0).mpr hx
  have hm : x % R < R := Nat.mod_lt _ hR0
  calc x / R * width + x % R < x / R * width + width := by omega
    _ = (x / R + 1) * width := by ring
    _ ≤ n * width := Nat.mul_le_mul_right _ hb

/-- Block widths and a packed address determine the source register in the binary directory. -/
theorem bankGatherDirectory {width R : List Bool → ℕ} (hw : DirectoryNat width)
    (hR : DirectoryNat R)
    {shape : List Bool → List Bool} {f : List Bool → ℕ} (hs : shape ∈ FP) (hf : DirectoryNat f) :
    DirectoryNat (fun x => bankGather (width (shape x)) (R (shape x)) (f x)) :=
  ((hf.div (hR.comp hs)).mul (hw.comp hs)).add (hf.mod (hR.comp hs))

/-! ## Words -/

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The top bit is the sign of a fitting integer. -/
theorem passBit_sign {q : ℕ} {z : ℤ} (hz : signedWordFits (2 ^ q) z) :
    modularBit ((z : ℤ) : Word q) ⟨2 ^ q - 1, by have := Nat.two_pow_pos q; omega⟩ = decide
      (z < 0) :=
  modularBit_sign_width (Nat.two_pow_pos q) hz

end RelativizedClasses
