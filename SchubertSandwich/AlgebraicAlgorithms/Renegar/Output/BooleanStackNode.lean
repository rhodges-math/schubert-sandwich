import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.BooleanStackAtomFrame
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Moment.MatchDirectory

/-! # Preselect atom values at the indexed prefix instructions -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Every decoded instruction occupies four bits: its tag, then the addressed atom value. -/
structure QEBooleanStackNodeReads (input : RealQEFormula) (row : Fin input.atomCount → SignType)
    (read : ℕ → Bool) : Prop where
  tag (node : Fin input.formula.size) (bit : Fin 3) :
    read (node.val * 4 + bit.val) =
      (qeBooleanStackInstruction input.formula node).node.1.testBit bit.val
  atom (node : Fin input.formula.size) (i : Fin input.atomCount)
    (h : qeBooleanStackInstruction input.formula node = .read i) :
    read (node.val * 4 + 3) = sampleAtomSignValue (input.sign i) (row i)

/-- Address the operand query bits and presence flag for each padded prefix node. -/
def qeBooleanStackNodeRegisters (V : LayerSchedule) (atoms nodes indexBits metadata : ℕ) :
    SturmMomentRegisters where
  active node := if node < nodes then 0 else V.width
  queryBit node bit := 1 + 2 ^ indexBits + qeBooleanStackSyntaxAddress metadata atoms indexBits
    node (3 + bit)
  wordBit _ _ := 0

/-- Compute the addressed register fields for each prefix node from compact dimensions. -/
theorem qeBooleanStackNodeRegisterDirectory {V : List Bool → LayerSchedule} (hV : LayerDirectory V)
    {atoms nodes indexBits metadata : List Bool → ℕ}
    (ha : DirectoryNat atoms) (hn : DirectoryNat nodes) (ht : UnaryFn indexBits) (hm : DirectoryNat
      metadata) :
    SturmMomentRegisterDirectory (fun x => qeBooleanStackNodeRegisters (V x) (atoms x) (nodes x)
      (indexBits x) (metadata x)) where
  active hf hd := .branch (hd.lt (hn.comp hf)) (.constant 0) (hV.width.comp hf)
  queryBit hf hd hb :=
    let c := DirectoryNat.constant
    let N := (DirectoryNat.twoPow ht).comp hf
    let T := (DirectoryNat.ofUnary ht).comp hf
    let origin := (c 1).add N
    let off := (ha.comp hf).mul (c 3)
    origin.add ((hm.comp hf).add (off.add ((hd.mul ((c 3).add T)).add ((c 3).add hb))))
  wordBit _ _ _ := .constant 0

/-- The three tag bits bypass the indexed selection. The fourth bit uses its match table. -/
def qeBooleanStackNodeMatch (nodePower indexBits wire : ℕ) : ℕ :=
  let n := 2 ^ indexBits
  let k := wire / n
  if k % 4 < 3 then 2 ^ nodePower * n else k / 4 * n + wire % n

/-- Locate either a node tag bit or the candidate atom truth bit for the selector. -/
def qeBooleanStackNodeValue (atoms nodePower indexBits metadata wire : ℕ) : ℕ :=
  let n := 2 ^ indexBits
  let k := wire / n
  let origin := 2 ^ nodePower * n
  if k % 4 < 3 then origin + (1 + n + qeBooleanStackSyntaxAddress metadata atoms indexBits
    (k / 4) (k % 4))
  else origin + (1 + wire % n)

/-- Pack each instruction's three tag bits and its selected atom value. -/
def qeBooleanStackNodeFrame (source : LayerSchedule) (atoms nodes nodePower indexBits metadata
    signs : ℕ) :
    LayerSchedule :=
  let V := qeBooleanStackAtomFrame source atoms indexBits metadata signs
  let E := qeBooleanStackNodeRegisters V atoms nodes indexBits metadata
  let M := sturmMomentMatchFrame V nodePower indexBits E
  let addr := qeBooleanStackNodeMatch nodePower indexBits
  sturmSelectionSchedule M indexBits (nodes * 4) addr addr addr
    (qeBooleanStackNodeValue atoms nodePower indexBits metadata)

/-- Compose the atom, operand match and instruction gather directories. -/
theorem qeBooleanStackNodeFrame_directory {source : List Bool → LayerSchedule}
    (hS : LayerDirectory source)
    {atoms nodes nodePower indexBits metadata signs : List Bool → ℕ}
    (ha : DirectoryNat atoms) (hn : DirectoryNat nodes) (hq : UnaryFn nodePower)
    (ht : UnaryFn indexBits) (hm : DirectoryNat metadata) (hs : DirectoryNat signs) :
    LayerDirectory (fun x => qeBooleanStackNodeFrame (source x) (atoms x) (nodes x) (nodePower x)
      (indexBits x) (metadata x) (signs x)) := by
  let V := qeBooleanStackAtomFrame_directory hS ha ht hm hs
  let M := sturmMomentMatchDirectory V hq ht (qeBooleanStackNodeRegisterDirectory V ha hn ht hm)
  have hMatch : SturmBitAddress (fun x => qeBooleanStackNodeMatch (nodePower x) (indexBits x)) := by
    intro shape wire hf hw
    let c := DirectoryNat.constant
    let n := (DirectoryNat.twoPow ht).comp hf
    let s := (DirectoryNat.twoPow hq).comp hf
    let k := hw.div n
    exact .branch ((k.mod (c 4)).lt (c 3)) (s.mul n) (((k.div (c 4)).mul n).add (hw.mod n))
  have hValue : SturmBitAddress (fun x => qeBooleanStackNodeValue (atoms x) (nodePower x)
    (indexBits x)
      (metadata x)) := by
    intro shape wire hf hw
    let c := DirectoryNat.constant
    let n := (DirectoryNat.twoPow ht).comp hf
    let s := (DirectoryNat.twoPow hq).comp hf
    let t := (DirectoryNat.ofUnary ht).comp hf
    let k := hw.div n
    let b := k.mod (c 4)
    let origin := s.mul n
    let address :=  (hm.comp hf).add (((ha.comp hf).mul (c 3)).add
      (((k.div (c 4)).mul ((c 3).add t)).add b))
    exact .branch (b.lt (c 3)) (origin.add (((c 1).add n).add address))
      (origin.add ((c 1).add (hw.mod n)))
  exact sturmSelectionScheduleDirectory M ht (hn.mul (.constant 4)) hMatch hMatch hMatch hValue

private theorem qeBooleanStackAtomCount_lt (m : ℕ) : m < 2 ^ (m.log2 + 1) := by
  simpa only [Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) m

private theorem qeBooleanStackNodeIndex_lt {m : ℕ} (instruction : SignInstruction m) :
    instruction.node.2 < 2 ^ (m.log2 + 1) := by
  cases instruction with
  | read i => exact i.isLt.trans (qeBooleanStackAtomCount_lt m)
  | literal _ | negate | conjoin | disjoin =>
    exact Nat.two_pow_pos _

private def qeBooleanStackKeyId (input : RealQEFormula) {q : ℕ} (node : Fin (2 ^ q)) :
    Fin (2 ^ (input.atomCount.log2 + 1)) :=
  if h : node.val < input.formula.size then
    let inst := qeBooleanStackInstruction input.formula ⟨node.val, h⟩
    ⟨inst.node.2, qeBooleanStackNodeIndex_lt inst⟩
  else 0

private theorem qeBooleanStackNodeKeyInput {source : LayerSchedule} {q metadata signs : ℕ}
    (packed : Fin source.literalCount → Bool) (input : RealQEFormula) (row : Fin input.atomCount
      → SignType)
    (h : QEBooleanStackReads input row (source.contents packed source.depth) metadata signs) :
    let t := input.atomCount.log2 + 1
    let V := qeBooleanStackAtomFrame source input.atomCount t metadata signs
    let E := qeBooleanStackNodeRegisters V input.atomCount input.formula.size t metadata
    SturmMomentKeyReads (q := q) E (V.contents packed V.depth)
      (fun i => decide (i.val < input.formula.size)) (qeBooleanStackKeyId input) := by
  intro t V E
  constructor
  · intro i
    by_cases hi : i.val < input.formula.size
    · change V.contents packed V.depth (if i.val < input.formula.size then 0 else V.width) = _
      rw [ite_eq_left hi, show decide (i.val < input.formula.size) = true from decide_eq_true hi]
      exact qeBooleanStackAtomFrame_true source input.atomCount t metadata signs packed
    · change V.contents packed V.depth (if i.val < input.formula.size then 0 else V.width) = _
      rw [ite_eq_right hi, decide_eq_false hi]
      exact contents_zero_outside V packed V.depth V.width (Nat.lt_irrefl _)
  · intro i hLive b hb
    have hi := of_decide_eq_true hLive
    let node : Fin input.formula.size := ⟨i.val, hi⟩
    let k : Fin (3 + t) := ⟨3 + b, Nat.add_lt_add_left hb _⟩
    change V.contents packed V.depth
      (1 + 2 ^ t + qeBooleanStackSyntaxAddress metadata input.atomCount t node.val k.val) = _
    rw [qeBooleanStackAtomFrame_retained, h.instructionBit node k, qeBooleanStackKeyId,
      dite_eq_left hi]
    have hn : ¬ k.val < 3 := by dsimp [k]; omega
    rw [prefixNodeBit, ite_eq_right hn]
    have he : k.val - 3 = b := by dsimp [k]; omega
    rw [he]

/-- Read each original instruction tag and the atom value it requests if it is a read. -/
theorem qeBooleanStackNodeFrame_reads {source : LayerSchedule} {q metadata signs : ℕ}
    (packed : Fin source.literalCount → Bool) (input : RealQEFormula) (row : Fin input.atomCount
      → SignType)
    (h : QEBooleanStackReads input row (source.contents packed source.depth) metadata signs)
    (hCount : input.formula.size ≤ 2 ^ q) :
    let S := qeBooleanStackNodeFrame source input.atomCount input.formula.size q
      (input.atomCount.log2 + 1) metadata signs
    QEBooleanStackNodeReads input row (S.contents packed S.depth) := by
  intro S
  let t := input.atomCount.log2 + 1
  let N := 2 ^ t
  let V := qeBooleanStackAtomFrame source input.atomCount t metadata signs
  let E := qeBooleanStackNodeRegisters V input.atomCount input.formula.size t metadata
  let M := sturmMomentMatchFrame V q t E
  let addr := qeBooleanStackNodeMatch q t
  let values := qeBooleanStackNodeValue input.atomCount q t metadata
  let read := M.contents packed M.depth
  have hKey := qeBooleanStackNodeKeyInput (q := q) packed input row h
  have hReduce (node : Fin input.formula.size) (bit : Fin 4) :
      S.contents packed S.depth (node.val * 4 + bit.val) =
        decide (∃ a : Fin N, read (addr ((node.val * 4 + bit.val) * N + a.val)) = true ∧
          read (values ((node.val * 4 + bit.val) * N + a.val)) = true) := by
    let out : Fin (input.formula.size * 4) := ⟨node.val * 4 + bit.val, block_address_lt node bit⟩
    have hs := sturmSelectionSchedule_eval (S := M) (p := t) addr addr addr values packed out
    have hContent := (S.eval_eq_contents packed out).symm.trans hs
    simpa only [out, ← and_assoc, and_self] using hContent
  have hAddresses (node : Fin input.formula.size) (bit : Fin 4) (a : Fin N) :
      addr ((node.val * 4 + bit.val) * N + a.val) =
        (if bit.val < 3 then 2 ^ q * N else node.val * N + a.val) ∧
      values ((node.val * 4 + bit.val) * N + a.val) =
        (if bit.val < 3 then 2 ^ q * N + (1 + N +
            qeBooleanStackSyntaxAddress metadata input.atomCount t node.val bit.val)
          else 2 ^ q * N + (1 + a.val)) := by
    let base : Fin (input.formula.size * 4) := ⟨node.val * 4 + bit.val, block_address_lt node bit⟩
    have hd := block_address_div base a
    have hm := block_address_mod base a
    change ((node.val * 4 + bit.val) * N + a.val) / N = node.val * 4 + bit.val at hd
    change ((node.val * 4 + bit.val) * N + a.val) % N = a.val at hm
    simp only [addr, values, qeBooleanStackNodeMatch, qeBooleanStackNodeValue, ← show N
      = 2 ^ t from rfl,
      hd, hm, block_address_div node bit, block_address_mod node bit]
    exact ⟨True.intro, True.intro⟩
  constructor
  · intro node bit
    let b : Fin 4 := bit.castLE (by decide)
    have hb : b.val < 3 := bit.isLt
    change S.contents packed S.depth (node.val * 4 + b.val) = _
    rw [hReduce node b]
    have ha (a : Fin N) : read (addr ((node.val * 4 + b.val) * N + a.val)) = true := by
      rw [(hAddresses node b a).1, ite_eq_left hb]
      exact (sturmMomentMatch_retained (S := V) (q := q) (t := t) E packed 0).trans
        (qeBooleanStackAtomFrame_true source input.atomCount t metadata signs packed)
    have hv (a : Fin N) : read (values ((node.val * 4 + b.val) * N + a.val)) =
        (qeBooleanStackInstruction input.formula node).node.1.testBit bit.val := by
      rw [(hAddresses node b a).2, ite_eq_left hb]
      apply (sturmMomentMatch_retained (S := V) (q := q) (t := t) E packed _).trans
      apply (qeBooleanStackAtomFrame_retained source input.atomCount t metadata signs
        packed _).trans
      let c : Fin (3 + t) := ⟨bit.val, bit.isLt.trans_le (Nat.le_add_right _ _)⟩
      exact (h.instructionBit node c).trans (ite_eq_left bit.isLt)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨a, _, he⟩
      exact (hv a).symm.trans he
    · intro he
      let a : Fin N := ⟨0, Nat.two_pow_pos _⟩
      exact ⟨a, ha a, (hv a).trans he⟩
  · intro node i hi
    let b : Fin 4 := 3
    let n : Fin (2 ^ q) := node.castLE hCount
    let a₀ : Fin N := i.castLE (qeBooleanStackAtomCount_lt input.atomCount).le
    have hn : n.val < input.formula.size := node.isLt
    change S.contents packed S.depth (node.val * 4 + b.val) = _
    rw [hReduce node b]
    have hId : qeBooleanStackKeyId input n = a₀ := by
      unfold qeBooleanStackKeyId
      rw [dite_eq_left hn]
      apply Fin.ext
      exact congrArg (fun instruction => instruction.node.2) hi
    have ha (a : Fin N) : read (addr ((node.val * 4 + b.val) * N + a.val)) = decide (a₀ = a) := by
      rw [(hAddresses node b a).1, ite_eq_right (by decide : ¬ b.val < 3)]
      have hs : read (node.val * N + a.val) =
          decide (decide (n.val < input.formula.size) = true ∧ qeBooleanStackKeyId input n = a) :=
        sturmMomentMatch_read (S := V) (q := q) (t := t) E packed _ _ hKey n a
      have hLive : decide (n.val < input.formula.size) = true := decide_eq_true hn
      exact hs.trans (by simp [hLive, hId])
    have hv : read (values ((node.val * 4 + b.val) * N + a₀.val)) =
        sampleAtomSignValue (input.sign i) (row i) := by
      rw [(hAddresses node b a₀).2, ite_eq_right (by decide : ¬ b.val < 3)]
      exact (sturmMomentMatch_retained (S := V) (q := q) (t := t) E packed _).trans
        ((qeBooleanStackAtomFrame_read packed input row h a₀).trans (dite_eq_left i.isLt))
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨a, he, hp⟩
      have ha₀ : a₀ = a := of_decide_eq_true ((ha a).symm.trans he)
      subst a
      exact hv.symm.trans hp
    · intro hp
      exact ⟨a₀, (ha a₀).trans (decide_eq_true rfl), hv.trans hp⟩

end RelativizedClasses
