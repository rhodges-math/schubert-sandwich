import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.BooleanStackAtom

/-! # The metadata and atomic truth operands of the Boolean stack -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Locate one of the three relation-tag bits for an atom. -/
def qeBooleanStackRelationAddress (metadata atom bit : ℕ) : ℕ :=
  metadata + (atom * 3 + bit)

/-- Locate a bit of the opcode or operand index for a prefix instruction. -/
def qeBooleanStackSyntaxAddress (metadata atoms indexBits node bit : ℕ) : ℕ :=
  metadata + (atoms * 3 + (node * (3 + indexBits) + bit))

/-- Locate one of the two sign bits for an input atom. -/
def qeBooleanStackSignAddress (signs atom bit : ℕ) : ℕ := signs + (atom * 2 + bit)

/-- Read a prefix instruction at a valid formula node index. -/
def qeBooleanStackInstruction {m : ℕ} (formula : SignFormula m) (node : Fin formula.size) :
    SignInstruction m :=
  formula.prefixInstructions[node.val]'(by
    simpa only [SignFormula.prefixInstructions_length] using node.isLt)

/-- A physical source supplies the original relation tags, prefix syntax and input sign row. -/
structure QEBooleanStackReads (input : RealQEFormula) (row : Fin input.atomCount → SignType)
    (read : ℕ → Bool) (metadata signs : ℕ) : Prop where
  relation (i : Fin input.atomCount) (bit : Fin 3) :
    read (qeBooleanStackRelationAddress metadata i.val bit.val) =
      (signTag (input.sign i)).testBit bit.val
  instructionBit (node : Fin input.formula.size) (bit : Fin (3 + (input.atomCount.log2 + 1))) :
    read (qeBooleanStackSyntaxAddress metadata input.atomCount (input.atomCount.log2 + 1)
      node.val bit.val) =
      prefixNodeBit (qeBooleanStackInstruction input.formula node).node bit.val
  sign (i : Fin input.atomCount) (bit : Fin 2) :
    read (qeBooleanStackSignAddress signs i.val bit.val) = recoverySignCode (row i) bit

/-- Route each atom circuit's relation and sign bits and zero its unused inputs. -/
def qeBooleanStackAtomRoute (atoms metadata signs wire : ℕ) : AddressedGate :=
  let i := wire / qeBooleanStackAtomWorker.width
  let bit := wire % qeBooleanStackAtomWorker.width
  if i < atoms then
    if bit < 3 then .copy (qeBooleanStackRelationAddress metadata i bit)
    else if bit < 5 then .copy (qeBooleanStackSignAddress signs i (bit - 3))
    else .constant false
  else .constant false

/-- Compute an atom input gate from the packed relation, sign and circuit addresses. -/
theorem qeBooleanStackAtomRoute_directory {atoms metadata signs wire : List Bool → ℕ}
    (ha : DirectoryNat atoms) (hm : DirectoryNat metadata) (hs : DirectoryNat signs)
      (hw : DirectoryNat wire) :
    DirectoryGate (fun x => qeBooleanStackAtomRoute (atoms x) (metadata x) (signs x) (wire x)) := by
  let c := DirectoryNat.constant
  let i := hw.div (c 24)
  let b := hw.mod (c 24)
  exact .branch (i.lt ha)
    (.branch (b.lt (c 3)) (.copy (hm.add ((i.mul (c 3)).add b)))
      (.branch (b.lt (c 5)) (.copy (hs.add ((i.mul (c 2)).add (b.sub (c 3))))) (.constant false)))
    (.constant false)

/-- The first bit is true. The source row follows the padded atom truth bank. -/
def qeBooleanStackAtomGather (atoms wire : ℕ) : AddressedGate :=
  if wire = 0 then .constant true
  else if wire ≤ atoms then .copy ((wire - 1) * qeBooleanStackAtomWorker.width)
  else .constant false

/-- Evaluate the atoms in parallel and carry the original registers beside their truth values. -/
def qeBooleanStackAtomFrame (source : LayerSchedule) (atoms indexBits metadata signs : ℕ)
    : LayerSchedule :=
  let W := qeBooleanStackAtomWorker.replicate (2 ^ indexBits)
  let A := source.routeInto (W.carryAlong source.width)
    (W.carryRoute (qeBooleanStackAtomRoute atoms metadata signs) AddressedGate.copy)
  sturmPackedOutput A (1 + 2 ^ indexBits) W.width source.width (qeBooleanStackAtomGather atoms)

/-- Compute the directory of the atom bank and the retained source. -/
theorem qeBooleanStackAtomFrame_directory {source : List Bool → LayerSchedule}
    (hS : LayerDirectory source)
    {atoms indexBits metadata signs : List Bool → ℕ} (ha : DirectoryNat atoms) (hi : UnaryFn
      indexBits)
    (hm : DirectoryNat metadata) (hs : DirectoryNat signs) :
    LayerDirectory (fun x => qeBooleanStackAtomFrame (source x) (atoms x) (indexBits x) (metadata x)
      (signs x)) := by
  let c := DirectoryNat.constant
  let W := qeBooleanStackAtomWorker_directory.replicate (DirectoryNat.twoPow hi)
  have A := hS.routeCarryAlong W hS.width
    (core := fun x => qeBooleanStackAtomRoute (atoms x) (metadata x) (signs x))
    (hold := fun _ => AddressedGate.copy)
    (fun hf _ hw => qeBooleanStackAtomRoute_directory (ha.comp hf) (hm.comp hf) (hs.comp hf) hw)
    (fun _ _ hw => DirectoryGate.copy hw)
  apply sturmPackedOutputDirectory A ((c 1).add (DirectoryNat.twoPow hi)) W.width hS.width
  intro shape layer wire hf _ hw
  exact .branch (hw.eq (c 0)) (.constant true)
    (.branch (hw.le (ha.comp hf)) (.copy ((hw.sub (c 1)).mul (c 24))) (.constant false))

/-- Read each original register after the leading flag and padded atom results. -/
theorem qeBooleanStackAtomFrame_retained (source : LayerSchedule) (atoms indexBits metadata
    signs : ℕ)
    (input : Fin source.literalCount → Bool) (k : ℕ) :
    let S := qeBooleanStackAtomFrame source atoms indexBits metadata signs
    S.contents input S.depth (1 + 2 ^ indexBits + k) = source.contents input source.depth k := by
  intro S
  let W := qeBooleanStackAtomWorker.replicate (2 ^ indexBits)
  let route := qeBooleanStackAtomRoute atoms metadata signs
  let A := source.routeInto (W.carryAlong source.width) (W.carryRoute route AddressedGate.copy)
  calc
    _ = if k < source.width then A.contents input A.depth (W.width + k) else false :=
      sturmPackedOutput_keep A (1 + 2 ^ indexBits) W.width source.width (qeBooleanStackAtomGather
        atoms) input k
    _ = _ := by
      by_cases h : k < source.width
      · rw [ite_eq_left h]
        exact sturmCarryAll_retained source W route input k
      · rw [ite_eq_right h]
        exact (contents_zero_outside source input _ k h).symm

private theorem qeBooleanStackAtomFrame_gather (source : LayerSchedule) (atoms indexBits
    metadata signs : ℕ)
    (input : Fin source.literalCount → Bool) (wire : Fin (1 + 2 ^ indexBits)) :
    let W := qeBooleanStackAtomWorker.replicate (2 ^ indexBits)
    let route := qeBooleanStackAtomRoute atoms metadata signs
    let A := source.routeInto (W.carryAlong source.width) (W.carryRoute route AddressedGate.copy)
    let S := qeBooleanStackAtomFrame source atoms indexBits metadata signs
    S.contents input S.depth wire.val = (qeBooleanStackAtomGather atoms wire.val).eval (A.contents
      input A.depth) := by
  intro W route A S
  exact sturmPackedOutput_read A (1 + 2 ^ indexBits) W.width source.width (qeBooleanStackAtomGather
    atoms) input wire

/-- The leading flag of the atom frame is true. -/
theorem qeBooleanStackAtomFrame_true (source : LayerSchedule) (atoms indexBits metadata signs : ℕ)
    (input : Fin source.literalCount → Bool) :
    let S := qeBooleanStackAtomFrame source atoms indexBits metadata signs
    S.contents input S.depth 0 = true := by
  intro S
  exact (qeBooleanStackAtomFrame_gather source atoms indexBits metadata signs input
    ⟨0, Nat.zero_lt_one.trans_le (Nat.le_add_right _ _)⟩).trans rfl

/-- Each genuine atom slot gives its test value and each padded slot is false. -/
theorem qeBooleanStackAtomFrame_read {source : LayerSchedule} {metadata signs : ℕ}
    (packed : Fin source.literalCount → Bool) (input : RealQEFormula) (row : Fin input.atomCount
      → SignType)
    (h : QEBooleanStackReads input row (source.contents packed source.depth) metadata signs)
    (i : Fin (2 ^ (input.atomCount.log2 + 1))) :
    let S := qeBooleanStackAtomFrame source input.atomCount (input.atomCount.log2 + 1)
      metadata signs
    S.contents packed S.depth (1 + i.val) =
      if hi : i.val < input.atomCount then sampleAtomSignValue (input.sign ⟨i.val, hi⟩) (row ⟨i.val,
        hi⟩) else false := by
  intro S
  let n := 2 ^ (input.atomCount.log2 + 1)
  let C := qeBooleanStackAtomWorker
  let B := C.replicate n
  let route := qeBooleanStackAtomRoute input.atomCount metadata signs
  let A := source.routeInto (B.carryAlong source.width) (B.carryRoute route AddressedGate.copy)
  let wire : Fin (1 + n) := ⟨1 + i.val, Nat.add_lt_add_left i.isLt _⟩
  have hRead := qeBooleanStackAtomFrame_gather source input.atomCount (input.atomCount.log2 + 1)
    metadata signs packed wire
  rw [hRead]
  have hz : wire.val ≠ 0 := by dsimp only [wire]; omega
  change (qeBooleanStackAtomGather input.atomCount wire.val).eval (A.contents packed A.depth) = _
  by_cases hi : i.val < input.atomCount
  · let j : Fin input.atomCount := ⟨i.val, hi⟩
    have hs : wire.val ≤ input.atomCount := by dsimp only [wire]; omega
    have he : wire.val - 1 = i.val := by dsimp only [wire]; omega
    rw [qeBooleanStackAtomGather, ite_eq_right hz, ite_eq_left hs, he, AddressedGate.eval,
      dite_eq_left hi]
    let args (s : Fin n) (b : Fin C.literalCount) := (route (s.val * C.width + b.val)).eval
      (source.contents packed source.depth)
    let loaded := fun a : Fin B.literalCount => (route a.val).eval (source.contents packed
      source.depth)
    let saved := fun a : Fin source.width => source.contents packed source.depth a.val
    have hPack : loaded = C.packBlocks args := by
      funext a
      obtain ⟨s, b, ha⟩ := exists_block_address a
      simp only [loaded, LayerSchedule.packBlocks, ha, block_address_div s b, block_address_mod s b,
        args]
      by_cases hb : b.val < C.literalCount
      · rw [dite_eq_left hb]
      · rw [dite_eq_right hb]
        change (qeBooleanStackAtomRoute input.atomCount metadata signs (s.val * C.width +
          b.val)).eval _ = false
        have hd : (s.val * C.width + b.val) / qeBooleanStackAtomWorker.width = s.val :=
          block_address_div s b
        have hm : (s.val * C.width + b.val) % qeBooleanStackAtomWorker.width = b.val :=
          block_address_mod s b
        simp only [qeBooleanStackAtomRoute, hd, hm, show ¬ b.val < 5 from hb, show ¬ b.val < 3 from
          fun h => hb (h.trans_le (by decide)), ite_false, AddressedGate.eval, ite_self]
    let zero : Fin C.width := ⟨0, by decide⟩
    have hz' : i.val * C.width + zero.val < B.width := block_address_lt i zero
    have hArg : args i = qeBooleanStackAtomBits (input.sign j) (row j) := by
      funext b
      let pos := b.castLE C.literalCount_le
      have hd : (i.val * C.width + b.val) / qeBooleanStackAtomWorker.width = i.val :=
        block_address_div i pos
      have hm : (i.val * C.width + b.val) % qeBooleanStackAtomWorker.width = b.val :=
        block_address_mod i pos
      by_cases hb : b.val < 3
      · simp only [args, route, qeBooleanStackAtomRoute, hd, hm, hi, hb, ite_true,
        AddressedGate.eval,
          qeBooleanStackAtomBits]
        exact h.relation j ⟨b.val, hb⟩
      · have hb₅ : b.val < 5 := b.isLt
        simp only [args, route, qeBooleanStackAtomRoute, hd, hm, hi, hb, hb₅, ite_true, ite_false,
          AddressedGate.eval, qeBooleanStackAtomBits]
        exact h.sign j ⟨b.val - 3, by omega⟩
    calc
      _ = (B.carryAlong source.width).contents (B.carryInputs loaded saved) B.depth
          (i.val * C.width + zero.val) :=
        congrFun (LayerSchedule.routeCarryAlong_contents source B source.width route
          AddressedGate.copy packed) _
      _ = B.contents loaded B.depth (i.val * C.width + zero.val) := B.carryAlong_core
        loaded saved hz'
      _ = C.contents (args i) C.depth zero.val := by rw [hPack, C.replicate_contents]
      _ = _ := by
        rw [hArg]
        exact (C.eval_eq_contents _ (0 : Fin C.resultCount)).symm.trans
          (qeBooleanStackAtomWorker_eval (input.sign j) (row j))
  · have hn : ¬ wire.val ≤ input.atomCount := by dsimp only [wire]; omega
    rw [qeBooleanStackAtomGather, ite_eq_right hz, ite_eq_right hn, AddressedGate.eval,
      dite_eq_right hi]

end RelativizedClasses
