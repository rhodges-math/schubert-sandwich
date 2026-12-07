import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.OperationDirectories

/-! # Directories for candidate register programs -/

namespace RelativizedClasses

open Complexity

/-! ## Operand gates -/

/-- The base polynomial record width is available through a binary directory. -/
theorem selRecordWidth_dir {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryNat (fun x => recordWidth (q x)) :=
  let n := DirectoryNat.twoPow hq
  ((DirectoryNat.constant 2).mul (n.mul n)).add n

/-- A family of operands whose gates are described on compact addresses. -/
def SrcDir (q : List Bool → ℕ) (S : List Bool → Src) : Prop :=
  ∀ {shape : List Bool → List Bool} {wire : List Bool → ℕ}, shape ∈ FP → DirectoryNat wire →
    DirectoryGate (fun x => (S (shape x)).gate (q (shape x)) (recordWidth (q (shape x))) (wire x))

namespace SrcDir

variable {q : List Bool → ℕ}

/-- A register index gives a directory for all bits of that source word. -/
theorem reg (hq : UnaryFn q) {i : List Bool → ℕ} (hi : DirectoryNat i) :
    SrcDir q (fun x => .reg (i x)) := by
  intro shape wire hs hw
  let n := DirectoryNat.twoPow (hq.comp hs)
  exact .copy (((selRecordWidth_dir (hq.comp hs)).add ((hi.comp hs).mul n)).add hw)

/-- A coefficient index gives a directory for the corresponding base numerator source. -/
theorem base (hq : UnaryFn q) {k : List Bool → ℕ} (hk : DirectoryNat k) :
    SrcDir q (fun x => .base (k x)) := by
  intro shape wire hs hw
  let n := DirectoryNat.twoPow (hq.comp hs)
  exact .copy (((hk.comp hs).mul n).add hw)

/-- The base denominator can be routed from the polynomial record uniformly. -/
theorem baseDen (hq : UnaryFn q) : SrcDir q (fun _ => .baseDen) := by
  intro shape wire hs hw
  let n := DirectoryNat.twoPow (hq.comp hs)
  exact .copy (((DirectoryNat.constant 2).mul (n.mul n)).add hw)

/-- A shifted constant word has a directory from its value and exponent. -/
theorem shl {v e : List Bool → ℕ} (hv : DirectoryNat v) (he : DirectoryNat e) :
    SrcDir q (fun x => .shl (v x) (e x)) := by
  intro shape wire hs hw
  have hp := ((he.comp hs).le hw).and ((hv.comp hs).testBit (hw.sub (he.comp hs)))
  exact .literal (hp.of_iff fun x => by simp [Bool.and_eq_true])

/-- The word for minus two to the specified exponent has a uniform source directory. -/
theorem negPow {e : List Bool → ℕ} (he : DirectoryNat e) : SrcDir q (fun x => .negPow (e x)) := by
  intro shape wire hs hw
  exact DirectoryGate.test ((he.comp hs).le hw)

/-- A polynomial-time branch test combines two source directories. -/
theorem ite {p : List Bool → Prop} [DecidablePred p] (hp : FPPred p) {S1 S2 : List Bool → Src}
    (h1 : SrcDir q S1) (h2 : SrcDir q S2) : SrcDir q (fun x => if p x then S1 x else S2 x) := by
  intro shape wire hs hw
  refine .equal (.branch (hp.comp hs) (h1 hs hw) (h2 hs hw)) fun x => ?_
  by_cases h : p (shape x)
  · simp only [h, ite_true]
  · simp only [h, ite_false]

end SrcDir

/-- A family of selector flags described on compact addresses. -/
def FlagDir (q : List Bool → ℕ) (F : List Bool → Flag) : Prop :=
  ∀ {shape : List Bool → List Bool}, shape ∈ FP → DirectoryGate (fun x => (F (shape x)).gate
    (q (shape x)))

/-- The sign bit at a fixed register has a gate directory. -/
theorem FlagDir.top {q : List Bool → ℕ} (hq : UnaryFn q) (i : ℕ) : FlagDir q (fun _ => .top i) := by
  intro shape hs
  let n := DirectoryNat.twoPow (hq.comp hs)
  exact SrcDir.reg hq (DirectoryNat.constant i) hs (n.sub (DirectoryNat.constant 1))

/-- The low bit at a fixed register has a gate directory. -/
theorem FlagDir.bit0 {q : List Bool → ℕ} (hq : UnaryFn q) (i : ℕ) : FlagDir q (fun _ =>
    .bit0 i) := by
  intro shape hs
  exact SrcDir.reg hq (DirectoryNat.constant i) hs (DirectoryNat.constant 0)

/-! ## Routers -/

/-- The binary operation routes both source words uniformly. -/
theorem binRoute_dir {q : List Bool → ℕ} (hq : UnaryFn q) {S1 S2 : List Bool → Src}
    (h1 : SrcDir q S1) (h2 : SrcDir q S2) :
    DirectoryRouter (fun shape _ wire => binRoute (q shape) (S1 shape) (S2 shape) wire) := by
  intro shape layer wire hs _ hw
  let n := DirectoryNat.twoPow (hq.comp hs)
  exact .equal (.branch (hw.lt n) (h1 hs hw) (h2 hs (hw.sub n))) fun x => rfl

/-- A uniform flag and two source directories give a uniform multiplexer router. -/
theorem muxRoute_dir {q : List Bool → ℕ} (hq : UnaryFn q) {F : List Bool → Flag}
    {S1 S2 : List Bool → Src} (hf : FlagDir q F) (h1 : SrcDir q S1) (h2 : SrcDir q S2) :
    DirectoryRouter (fun shape _ wire => muxRoute (q shape) ((F shape).gate (q shape)) (S1 shape)
      (S2 shape) wire) := by
  intro shape layer wire hs _ hw
  let n := DirectoryNat.twoPow (hq.comp hs)
  let c := DirectoryNat.constant
  exact .equal (.branch (hw.eq (c 0)) (hf hs)
    (.branch ((hw.sub (c 1)).lt n) (h1 hs (hw.sub (c 1))) (h2 hs ((hw.sub (c 1)).sub n))))
      fun x => rfl

/-- The real, imaginary and denominator sources determine a uniform Taylor router. -/
theorem taylorRoute_dir {q : List Bool → ℕ} (hq : UnaryFn q) {S0 S1 S2 : List Bool → Src}
    (h0 : SrcDir q S0) (h1 : SrcDir q S1) (h2 : SrcDir q S2) :
    DirectoryRouter (fun shape _ wire => taylorRoute (q shape) (S0 shape) (S1 shape)
      (S2 shape) wire) := by
  intro shape layer wire hs _ hw
  let n := DirectoryNat.twoPow (hq.comp hs)
  let L := selRecordWidth_dir (hq.comp hs)
  let u := hw.sub L
  exact .equal (.branch (hw.lt L) (.copy hw) (.branch (u.lt n) (h0 hs u)
    (.branch (u.lt ((DirectoryNat.constant 2).mul n)) (h1 hs (u.sub n))
      (h2 hs (u.sub ((DirectoryNat.constant 2).mul n)))))) fun x => rfl

/-- The identity wire router copies each addressed wire. -/
theorem copyRouter_dir : DirectoryRouter (fun (_ : List Bool) _ wire => AddressedGate.copy wire) :=
  fun _ _ hw => .copy hw

/-- The flag selector has a uniform gate directory. -/
theorem flagSel_dir : DirectoryRouter (fun (_ : List Bool) _ wire => flagSel wire) := by
  intro shape layer wire _ _ hw
  exact .equal (.branch (hw.eq (DirectoryNat.constant 0)) (.copy (DirectoryNat.constant 0))
    (DirectoryGate.constant false)) fun x => rfl

/-- The quotient-root routing selects the prescribed rows at the requested root index. -/
theorem rootSel_dir {q d j : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat d)
    (hj : DirectoryNat j) :
    DirectoryRouter (fun shape _ wire => rootSel (q shape) (d shape) (j shape)
      (rcSchedule (q shape) (d shape) (j shape)).resultCount
      (rcSchedule (q shape) (d shape) (j shape + 1)).resultCount wire) := by
  intro shape layer wire hs _ hw
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow (hq.comp hs)
  let R := n.add (n.mul n)
  let reg := hw.div n
  let b := hw.mod n
  let jj := hj.comp hs
  let dd := hd.comp hs
  let F := fun x => (2 ^ q (shape x) + 2 ^ q (shape x) * 2 ^ q (shape x) : ℕ)
  have hF : ∀ i x, (rcSchedule (q (shape x)) (d (shape x)) i).resultCount = F x := fun _ _ => rfl
  have g3 : DirectoryGate (fun x => if wire x % 2 ^ q (shape x) = 0 then
      (if j (shape x) + 1 = d (shape x) then AddressedGate.constant true else .copy (F x))
      else .constant false) :=
    .branch (b.eq (c 0)) (.branch ((jj.add (c 1)).eq dd) (DirectoryGate.constant true) (.copy R))
      (DirectoryGate.constant false)
  have g4 : DirectoryGate (fun x => if j (shape x) + 1 = d (shape x) then
      AddressedGate.copy (F x + (F x + ((d (shape x) - 1) * 2 ^ q (shape x) + wire x % 2 ^ q
        (shape x))))
      else .copy (F x + (2 ^ q (shape x) + (j (shape x) * 2 ^ q (shape x) + wire x % 2 ^ q
        (shape x))))) :=
    .branch ((jj.add (c 1)).eq dd) (.copy (R.add (R.add (((dd.sub (c 1)).mul n).add b))))
      (.copy (R.add (n.add ((jj.mul n).add b))))
  have g5 : DirectoryGate (fun x => if j (shape x) + 1 = d (shape x) then
      AddressedGate.copy (F x + (F x + (d (shape x) * 2 ^ q (shape x) + wire x % 2 ^ q (shape x))))
      else .copy (F x + (2 ^ q (shape x) + ((j (shape x) + 1) * 2 ^ q (shape x) + wire x % 2 ^ q
        (shape x))))) :=
    .branch ((jj.add (c 1)).eq dd) (.copy (R.add (R.add ((dd.mul n).add b))))
      (.copy (R.add (n.add (((jj.add (c 1)).mul n).add b))))
  have g0 : DirectoryGate (fun x => if wire x % 2 ^ q (shape x) = 0 then AddressedGate.copy 0
      else .constant false) :=
    .branch (b.eq (c 0)) (.copy (c 0)) (DirectoryGate.constant false)
  have g1 : DirectoryGate (fun x => if j (shape x) = 0 then AddressedGate.constant false
      else .copy (2 ^ q (shape x) + ((j (shape x) - 1) * 2 ^ q (shape x) + wire x % 2 ^ q
        (shape x)))) :=
    .branch (jj.eq (c 0)) (DirectoryGate.constant false) (.copy (n.add (((jj.sub (c 1)).mul
      n).add b)))
  have g2 : DirectoryGate (fun x =>
      AddressedGate.copy (2 ^ q (shape x) + (j (shape x) * 2 ^ q (shape x) + wire x % 2 ^ q
        (shape x)))) :=
    .copy (n.add ((jj.mul n).add b))
  refine .equal (.branch (reg.eq (c 0)) g0 (.branch (reg.eq (c 1)) g1 (.branch (reg.eq (c 2)) g2
    (.branch (reg.eq (c 3)) g3 (.branch (reg.eq (c 4)) g4 g5))))) fun x => rfl

/-! ## Good instruction families -/

/-- A family of instructions with directory-described parts and unary operation depth. -/
structure IGood (q : List Bool → ℕ) (ι : List Bool → Instr) : Prop where
  size : ∃ m, ∀ x, (ι x).size = m
  opDir : LayerDirectory (fun x => (ι x).op (q x))
  opDepth : UnaryFn (fun x => ((ι x).op (q x)).depth)
  sel : DirectoryRouter (fun shape _ wire => (ι shape).sel (q shape) wire)
  route : DirectoryRouter (fun shape _ wire => (ι shape).route (q shape) wire)

namespace IGood

variable {q : List Bool → ℕ} (hq : UnaryFn q)
include hq

/-- The shifted root instruction has uniform routing and unary-computable depth. -/
theorem root {d j Ep Em : List Bool → ℕ} (hd : DirectoryNat d) (hj : DirectoryNat j)
    (hEp : DirectoryNat Ep) (hEm : DirectoryNat Em) :
    IGood q (fun x => .root (d x) (j x) (Ep x) (Em x)) :=
  ⟨⟨6, fun _ => rfl⟩, rootCoreDirectory hq hd hj, rootCoreDepth_unary hq hd, rootSel_dir hq hd hj,
    taylorRoute_dir (S0 := fun _ => .shl 0 0) (S1 := fun x => .shl 1 (Ep x)) (S2 := fun x =>
      .shl 1 (Em x)) hq
      (SrcDir.shl (DirectoryNat.constant 0) (DirectoryNat.constant 0))
      (SrcDir.shl (DirectoryNat.constant 1) hEp) (SrcDir.shl (DirectoryNat.constant 1) hEm)⟩

/-- The binary instruction has uniform routing and unary-computable depth. -/
theorem bin (o : BinOp) {S1 S2 : List Bool → Src} (h1 : SrcDir q S1) (h2 : SrcDir q S2) :
    IGood q (fun x => .bin o (S1 x) (S2 x)) :=
  ⟨⟨1, fun _ => rfl⟩, binOpDirectory hq o, binOpDepth_unary hq o, copyRouter_dir,
    binRoute_dir hq h1 h2⟩

/-- The conditional word instruction has uniform routing and unary-computable depth. -/
theorem mux {F : List Bool → Flag} {S1 S2 : List Bool → Src} (hf : FlagDir q F) (h1 : SrcDir q S1)
    (h2 : SrcDir q S2) : IGood q (fun x => .mux (F x) (S1 x) (S2 x)) :=
  ⟨⟨1, fun _ => rfl⟩, wordMuxDirectory (DirectoryNat.twoPow hq), UnaryFn.const 3, copyRouter_dir,
    muxRoute_dir hq hf h1 h2⟩

/-- The nonzero instruction has uniform routing and unary-computable depth. -/
theorem nz {S : List Bool → Src} (h : SrcDir q S) : IGood q (fun x => .nz (S x)) :=
  ⟨⟨1, fun _ => rfl⟩, balancedDisjunctionDirectory hq, hq, flagSel_dir,
    fun hs _ hw => h hs hw⟩

/-- The fixed-scale floor instruction has uniform routing and unary-computable depth. -/
theorem floor {w p : List Bool → ℕ} (hw : DirectoryNat w) (hp : DirectoryNat p) {S1 S2 : List
    Bool → Src}
    (h1 : SrcDir q S1) (h2 : SrcDir q S2) : IGood q (fun x => .floor (w x) (p x) (S1 x) (S2 x)) :=
  ⟨⟨1, fun _ => rfl⟩, scaledFloorDirectory hq hw hp, scaledFloorDepth_unary hq w p, copyRouter_dir,
    binRoute_dir hq h1 h2⟩

/-- The dyadic evaluation instruction has uniform routing and unary-computable depth. -/
theorem eval {d c : List Bool → ℕ} (hd : DirectoryNat d) (hc : DirectoryNat c) {S : List Bool → Src}
    (h : SrcDir q S) : IGood q (fun x => .eval (d x) (c x) (S x)) :=
  ⟨⟨1, fun _ => rfl⟩, taylorAtRecordDirectory hq hd, taylorAtRecordDepth_unary hq d, copyRouter_dir,
    taylorRoute_dir (S0 := S) (S1 := fun _ => .shl 0 0) (S2 := fun x => .shl 1 (c x)) hq h
      (SrcDir.shl (DirectoryNat.constant 0) (DirectoryNat.constant 0))
      (SrcDir.shl (DirectoryNat.constant 1) hc)⟩

/-- A uniform addressed gate family defines a uniform gate instruction. -/
theorem gate {g : List Bool → ℕ → AddressedGate} (hg : DirectoryRouter (fun shape _ wire =>
    g shape wire)) :
    IGood q (fun x => .gate (g x)) :=
  ⟨⟨1, fun _ => rfl⟩, LayerDirectory.source (DirectoryNat.twoPow hq), UnaryFn.const 0,
    copyRouter_dir, hg⟩

end IGood

/-! ## Programs -/

/-- A uniform instruction gives a uniform directory for the next file state. -/
theorem Instr.step_directory {q : List Bool → ℕ} (hq : UnaryFn q) {ι : List Bool → Instr}
    (h : IGood q ι) {M : List Bool → LayerSchedule} (hM : LayerDirectory M) {k : List Bool → ℕ}
    (hk : DirectoryNat k) : LayerDirectory (fun x => (ι x).step (M x) (q x) (k x)) := by
  obtain ⟨m, hm⟩ := h.size
  let n := DirectoryNat.twoPow hq
  have hW : DirectoryNat (fun x => recordWidth (q x) + k x * 2 ^ q x) := (selRecordWidth_dir
    hq).add (hk.mul n)
  have hm' : DirectoryNat (fun x => (ι x).size) := (DirectoryNat.constant m).congr fun x =>
    (hm x).symm
  have e : (fun x => (ι x).step (M x) (q x) (k x)) = fun x => fileStep (M x)
      (recordWidth (q x) + k x * 2 ^ q x) (2 ^ q x) (ι x).size ((ι x).op (q x)) ((ι x).sel (q x))
      ((ι x).route (q x)) := funext fun x => Instr.step_eq (M x) (q x) (k x) (ι x)
  rw [e]
  exact fileStep_directory hM h.opDir hW n hm' h.sel h.route

/-- A uniform instruction extends a unary-depth register file by a unary-depth step. -/
theorem Instr.step_depth_unary {q : List Bool → ℕ} {ι : List Bool → Instr} (h : IGood q ι)
    {M : List Bool → LayerSchedule} (hM : UnaryFn (fun x => (M x).depth)) (k : List Bool → ℕ) :
    UnaryFn (fun x => ((ι x).step (M x) (q x) (k x)).depth) := by
  have := fileStep_depth_unary hM h.opDepth (fun x => recordWidth (q x) + k x * 2 ^ q x)
    (fun x => 2 ^ q x) (fun x => (ι x).size) (fun x => (ι x).sel (q x)) (fun x => (ι x).route (q x))
  exact this.of_eq fun x => by rw [Instr.step_eq]

/-- A finite list of uniform instructions gives a uniform directory for the executed program. -/
theorem runProg_directory {q : List Bool → ℕ} (hq : UnaryFn q) :
    ∀ (fs : List (List Bool → Instr)), (∀ f ∈ fs, IGood q f) →
      ∀ {M : List Bool → LayerSchedule}, LayerDirectory M → ∀ {k : List Bool → ℕ}, DirectoryNat k →
        LayerDirectory (fun x => runProg (q x) (fs.map (fun f => f x)) (M x) (k x))
  | [], _, _, hM, _, _ => hM
  | f :: rest, hfs, _, hM, k, hk => by
    have hf := hfs f (List.mem_cons_self ..)
    obtain ⟨m, hm⟩ := hf.size
    have hk' : DirectoryNat (fun x => k x + (f x).size) :=
      (hk.add (DirectoryNat.constant m)).congr fun x => by rw [hm x]
    exact runProg_directory hq rest (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
      (Instr.step_directory hq hf hM hk) hk'

/-- A finite list of uniform instructions preserves unary computability of the program depth. -/
theorem runProg_depth_unary {q : List Bool → ℕ} :
    ∀ (fs : List (List Bool → Instr)), (∀ f ∈ fs, IGood q f) →
      ∀ {M : List Bool → LayerSchedule}, UnaryFn (fun x => (M x).depth) → ∀ (k : List Bool → ℕ),
        UnaryFn (fun x => (runProg (q x) (fs.map (fun f => f x)) (M x) (k x)).depth)
  | [], _, _, hM, _ => hM
  | f :: rest, hfs, _, hM, k =>
    runProg_depth_unary rest (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
      (Instr.step_depth_unary (hfs f (List.mem_cons_self ..)) hM k) (fun x => k x + (f x).size)

end RelativizedClasses
