import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleFamilyInputAt
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Arms

/-! # A balanced adjacent-pair network with retained auxiliary inputs -/

namespace RelativizedClasses

open Complexity

/-- Read one pair of adjacent child frames, followed by the common auxiliary frame. -/
def signMergePairArguments (child count : ℕ) (prior : ℕ → Bool) (pair bit : ℕ) : Bool :=
  if bit < 2 * child then prior (pair * (2 * child) + bit)
  else prior (count * (2 * child) + (bit - 2 * child))

/-- The first child read of pair `j` starts at child slot `2 * j` in the preceding level. -/
theorem signMergePairArguments_left {child : ℕ} (count : ℕ) (prior : ℕ → Bool)
    (pair : ℕ) (bit : Fin child) :
    signMergePairArguments child count prior pair bit.val = prior ((2 * pair) * child +
      bit.val) := by
  have h : bit.val < 2 * child := by have hb := bit.isLt; omega
  rw [signMergePairArguments, ite_eq_left h, ← Nat.mul_assoc, Nat.mul_comm pair 2]

/-- The second child read of pair `j` starts at child slot `2 * j + 1` in the preceding level. -/
theorem signMergePairArguments_right {child : ℕ} (count : ℕ) (prior : ℕ → Bool)
    (pair : ℕ) (bit : Fin child) :
    signMergePairArguments child count prior pair (child + bit.val) =
      prior ((2 * pair + 1) * child + bit.val) := by
  have h : child + bit.val < 2 * child := by have hb := bit.isLt; omega
  rw [signMergePairArguments, ite_eq_left h, ← Nat.mul_assoc, Nat.mul_comm pair 2,
    Nat.add_mul, Nat.one_mul, Nat.add_assoc]

/-- Route each circuit's two adjacent child packets and the shared auxiliary suffix, clearing padded
workspace positions. -/
def signMergeRoundRead (child count : ℕ) (pair : LayerSchedule) (wire : ℕ) : AddressedGate :=
  let block := wire / pair.width
  let bit := wire % pair.width
  if bit < pair.literalCount then
    if bit < 2 * child then .copy (block * (2 * child) + bit)
    else .copy (count * (2 * child) + (bit - 2 * child))
  else .constant false

private abbrev signMergeRoundBank (pair : ℕ → LayerSchedule) (count : ℕ) : LayerSchedule :=
  parallelScheduleFamily pair count (pair 0).width (pair 0).depth

private abbrev signMergeRoundFrame (source : LayerSchedule) (pair : ℕ → LayerSchedule)
    (child count aux : ℕ) : LayerSchedule :=
  let bank := signMergeRoundBank pair count
  source.routeInto (bank.carryAlong aux) (bank.carryRoute (signMergeRoundRead child count (pair 0))
    (fun wire => .copy (count * (2 * child) + wire)))

/-- Put the parents in a dense bank and retain the auxiliary prefix at its end. -/
def signMergeRoundCollect (count parent stride wire : ℕ) : AddressedGate :=
  if wire < count * parent then .copy (wire / parent * stride + wire % parent)
  else .copy (count * stride + (wire - count * parent))

/-- Run one level of pair circuits in parallel, collect consecutive parent packets and retain the
auxiliary registers at the end. -/
abbrev signMergeRound (source : LayerSchedule) (pair : ℕ → LayerSchedule)
    (child parent count aux : ℕ) : LayerSchedule :=
  (signMergeRoundFrame source pair child count aux).routeInto (bitSource (count * parent + aux))
    (signMergeRoundCollect count parent (pair 0).width)

private theorem signMergeRoundRead_pack (child count : ℕ) (pair : ℕ → LayerSchedule)
    (hWidth : ∀ j : Fin count, (pair j.val).width = (pair 0).width)
    (hDepth : ∀ j : Fin count, (pair j.val).depth = (pair 0).depth)
    (hLiteral : ∀ j : Fin count, (pair j.val).literalCount = (pair 0).literalCount)
    (prior : ℕ → Bool) :
    (fun i : Fin (signMergeRoundBank pair count).literalCount =>
      (signMergeRoundRead child count (pair 0) i.val).eval prior) =
    parallelScheduleInputs (width := (pair 0).width) (fun (j : Fin count) (b : Fin (pair
      j.val).literalCount) =>
      signMergePairArguments child count prior j.val b.val) := by
  funext wire
  obtain ⟨j, b, hi⟩ := exists_block_address wire
  have he : wire = ⟨j.val * (pair 0).width + b.val, block_address_lt j b⟩ := Fin.ext hi
  rw [he, parallelScheduleInputs_at hWidth hDepth]
  simp only [signMergeRoundRead, block_address_div j b, block_address_mod j b,
    LayerSchedule.contents]
  by_cases hb : b.val < (pair 0).literalCount
  · rw [ite_eq_left hb, dite_eq_left (show b.val < (pair j.val).literalCount by rwa [hLiteral j]),
      signMergePairArguments]
    by_cases h : b.val < 2 * child <;> simp only [h, ite_true, ite_false, AddressedGate.eval]
  · rw [ite_eq_right hb, dite_eq_right (show ¬ b.val < (pair j.val).literalCount by rwa
    [hLiteral j]),
      AddressedGate.eval]

private theorem signMergeRoundFrame_contents {source : LayerSchedule} {pair : ℕ → LayerSchedule}
    {child count aux : ℕ}
    (hWidth : ∀ j : Fin count, (pair j.val).width = (pair 0).width)
    (hDepth : ∀ j : Fin count, (pair j.val).depth = (pair 0).depth)
    (hLiteral : ∀ j : Fin count, (pair j.val).literalCount = (pair 0).literalCount)
    (input : Fin source.literalCount → Bool) :
    let prior := source.contents input source.depth
    let bank := signMergeRoundBank pair count
    let operands (j : Fin count) (b : Fin (pair j.val).literalCount) :=
      signMergePairArguments child count prior j.val b.val
    let saved (b : Fin aux) := prior (count * (2 * child) + b.val)
    let middle := signMergeRoundFrame source pair child count aux
    middle.contents input middle.depth =
      (bank.carryAlong aux).contents (bank.carryInputs (parallelScheduleInputs operands) saved)
        bank.depth := by
  intro prior bank operands saved middle
  rw [LayerSchedule.routeCarryAlong_contents, signMergeRoundRead_pack child count pair hWidth
    hDepth hLiteral]
  rfl

/-- Each parent reads exactly its own two children and the shared auxiliary frame. -/
theorem signMergeRound_read {source : LayerSchedule} {pair : ℕ → LayerSchedule} {child parent
    count aux : ℕ}
    (hWidth : ∀ j : Fin count, (pair j.val).width = (pair 0).width)
    (hDepth : ∀ j : Fin count, (pair j.val).depth = (pair 0).depth)
    (hLiteral : ∀ j : Fin count, (pair j.val).literalCount = (pair 0).literalCount)
    (input : Fin source.literalCount → Bool) (j : Fin count) (hParent : parent = (pair
      j.val).resultCount)
    (b : Fin parent) :
    let S := signMergeRound source pair child parent count aux
    let args (i : Fin (pair j.val).literalCount) :=
      signMergePairArguments child count (source.contents input source.depth) j.val i.val
    S.contents input S.depth (j.val * parent + b.val) = (pair j.val).circuit.eval args
      (b.cast hParent) := by
  intro S args
  let i : Fin (count * parent + aux) :=
    ⟨j.val * parent + b.val, (block_address_lt j b).trans_le (Nat.le_add_right _ _)⟩
  rw [LayerSchedule.routeInto_contents, bitSource_contents (i := i)]
  have hFit := block_address_lt j b
  change (signMergeRoundCollect count parent (pair 0).width (j.val * parent + b.val)).eval _ = _
  rw [signMergeRoundCollect, ite_eq_left hFit, block_address_div j b, block_address_mod j b,
    AddressedGate.eval,
    signMergeRoundFrame_contents hWidth hDepth hLiteral]
  let bank := signMergeRoundBank pair count
  let bit : Fin (pair 0).width := ((b.cast hParent).castLE (pair j.val).resultCount_le).cast
    (hWidth j)
  have hBound : j.val * (pair 0).width + b.val < bank.width := block_address_lt j bit
  rw [bank.carryAlong_core _ _ hBound]
  have he := parallelScheduleFamily_contents hWidth hDepth (fun j i =>
    signMergePairArguments child count (source.contents input source.depth) j.val i.val)
    (pair 0).depth j bit
  refine he.trans ?_
  rw [← hDepth j]
  exact ((pair j.val).eval_eq_contents args (b.cast hParent)).symm

/-- The auxiliary frame is copied intact across the routing and all pair layers. -/
theorem signMergeRound_aux {source : LayerSchedule} {pair : ℕ → LayerSchedule} {child parent
    count aux : ℕ}
    (input : Fin source.literalCount → Bool) (b : Fin aux) :
    let S := signMergeRound source pair child parent count aux
    S.contents input S.depth (count * parent + b.val) =
      source.contents input source.depth (count * (2 * child) + b.val) := by
  intro S
  rw [LayerSchedule.routeInto_contents, bitSource_contents (i := ⟨_, Nat.add_lt_add_left b.isLt _⟩)]
  have hb : ¬ count * parent + b.val < count * parent := by omega
  rw [signMergeRoundCollect, ite_eq_right hb, Nat.add_sub_cancel_left, AddressedGate.eval,
    LayerSchedule.routeCarryAlong_contents]
  exact (signMergeRoundBank pair count).carryAlong_retained _ _ le_rfl b

/-- A merge round adds one pair circuit depth and two routing layers to the source. -/
theorem signMergeRound_depth (source : LayerSchedule) (pair : ℕ → LayerSchedule) (child parent
    count aux : ℕ) :
    (signMergeRound source pair child parent count aux).depth = source.depth + (pair 0).depth
      + 2 := by
  change source.depth + (1 + (pair 0).depth) + (1 + 0) = _
  omega

/-- A member of one level is addressed using its pair number as well as its local layer and wire. -/
def SignMergePairRouter (pair : List Bool → ℕ → LayerSchedule) : Prop :=
  ∀ {shape : List Bool → List Bool} {block layer wire : List Bool → ℕ},
    shape ∈ FP → DirectoryNat block → DirectoryNat layer → DirectoryNat wire →
    DirectoryGate (fun x => (pair (shape x) (block x)).gate (layer x) (wire x))

/-- Compute the directory of a merge round from the common pair dimensions and the indexed pair
circuit directories. -/
theorem signMergeRoundDirectory {source : List Bool → LayerSchedule} {pair : List Bool → ℕ
    → LayerSchedule}
    (hS : LayerDirectory source) (hP : LayerDirectory (fun x => pair x 0))
    (hPair : SignMergePairRouter pair)
    {child parent count aux : List Bool → ℕ} (hc : DirectoryNat child) (hp : DirectoryNat parent)
    (hn : DirectoryNat count) (ha : DirectoryNat aux) :
    LayerDirectory (fun x => signMergeRound (source x) (pair x) (child x) (parent x) (count x)
      (aux x)) := by
  let two := DirectoryNat.constant 2
  let block := two.mul hc
  let base := hn.mul block
  have hMiddle : LayerDirectory
      (fun x => signMergeRoundFrame (source x) (pair x) (child x) (count x) (aux x)) := by
    apply hS.routeCarryAlong (parallelScheduleFamilyDirectory hn hP.width hP.depth hPair) ha
    · intro shape layer wire hs _ hw
      let w := hP.width.comp hs
      let b := block.comp hs
      let slot := hw.div w
      let bit := hw.mod w
      exact .branch (bit.lt (hP.literalCount.comp hs))
        (.branch (bit.lt b) (.copy ((slot.mul b).add bit))
          (.copy ((base.comp hs).add (bit.sub b)))) (DirectoryGate.constant false)
    · intro shape layer wire hs _ hw
      exact .copy ((base.comp hs).add hw)
  let outputBase := hn.mul hp
  apply hMiddle.routeInto (LayerDirectory.source (outputBase.add ha))
  intro shape layer wire hs _ hw
  let p := hp.comp hs
  let stride := hP.width.comp hs
  let endTable := outputBase.comp hs
  exact .branch (hw.lt endTable) (.copy (((hw.div p).mul stride).add (hw.mod p)))
    (.copy (((hn.comp hs).mul stride).add (hw.sub endTable)))

/-- Level zero is the dense leaf table bank. A successor merges its adjacent pairs. -/
def signMergeNetwork (levels aux : ℕ) (frame : ℕ → ℕ) (pair : ℕ → ℕ → LayerSchedule) :
    ℕ → LayerSchedule
  | 0 => bitSource (2 ^ levels * frame 0 + aux)
  | k + 1 => signMergeRound (signMergeNetwork levels aux frame pair k) (pair k) (frame k)
      (frame (k + 1)) (2 ^ (levels - (k + 1))) aux

/-- Every level has the same literal count, consisting of all leaf packets and the shared auxiliary
suffix. -/
theorem signMergeNetwork_literalCount (levels aux : ℕ) (frame : ℕ → ℕ) (pair : ℕ → ℕ →
    LayerSchedule)
    (r : ℕ) : (signMergeNetwork levels aux frame pair r).literalCount = 2 ^ levels * frame
      0 + aux := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

/-- At level `r`, there are `2^(levels - r)` table packets followed by the auxiliary suffix. -/
theorem signMergeNetwork_resultCount (levels aux : ℕ) (frame : ℕ → ℕ) (pair : ℕ → ℕ → LayerSchedule)
    (r : ℕ) : (signMergeNetwork levels aux frame pair r).resultCount =
      2 ^ (levels - r) * frame r + aux := by
  cases r
  · rw [Nat.sub_zero]
    rfl
  · rfl

private theorem signMergeNetwork_pairCount {levels r : ℕ} (hr : r < levels) (child : ℕ) :
    2 ^ (levels - (r + 1)) * (2 * child) = 2 ^ (levels - r) * child := by
  rw [show levels - r = levels - (r + 1) + 1 from by omega, pow_succ, Nat.mul_assoc]

/-- The dense parent bank at a successor level has exactly the adjacent-pair semantics. -/
theorem signMergeNetwork_read {levels aux r : ℕ} (frame : ℕ → ℕ) (pair : ℕ → ℕ → LayerSchedule)
    (hWidth : ∀ j : Fin (2 ^ (levels - (r + 1))), (pair r j.val).width = (pair r 0).width)
    (hDepth : ∀ j : Fin (2 ^ (levels - (r + 1))), (pair r j.val).depth = (pair r 0).depth)
    (hLiteral : ∀ j : Fin (2 ^ (levels - (r + 1))), (pair r j.val).literalCount = (pair r
      0).literalCount)
    (input : Fin (signMergeNetwork levels aux frame pair r).literalCount → Bool)
    (j : Fin (2 ^ (levels - (r + 1)))) (hParent : frame (r + 1) = (pair r j.val).resultCount)
    (b : Fin (frame (r + 1))) :
    let prior := signMergeNetwork levels aux frame pair r
    let S := signMergeNetwork levels aux frame pair (r + 1)
    let args (i : Fin (pair r j.val).literalCount) :=
      signMergePairArguments (frame r) (2 ^ (levels - (r + 1))) (prior.contents input prior.depth)
        j.val i.val
    S.contents input S.depth (j.val * frame (r + 1) + b.val) =
      (pair r j.val).circuit.eval args (b.cast hParent) :=
  signMergeRound_read hWidth hDepth hLiteral input j hParent b

/-- Every level, including the root, retains the original coefficient input bits. -/
theorem signMergeNetwork_aux {levels aux : ℕ} (frame : ℕ → ℕ) (pair : ℕ → ℕ → LayerSchedule)
    (r : ℕ) (hr : r ≤ levels) (input : Fin (signMergeNetwork levels aux frame pair r).literalCount
      → Bool)
    (b : Fin aux) :
    (signMergeNetwork levels aux frame pair r).contents input (signMergeNetwork levels aux
      frame pair r).depth
      (2 ^ (levels - r) * frame r + b.val) =
      input ⟨2 ^ levels * frame 0 + b.val, by
        rw [signMergeNetwork_literalCount]
        exact Nat.add_lt_add_left b.isLt _⟩ := by
  induction r with
  | zero =>
    rw [Nat.sub_zero]
    exact bitSource_contents input ⟨_, Nat.add_lt_add_left b.isLt _⟩
  | succ r ih =>
    have h := signMergeRound_aux (source := signMergeNetwork levels aux frame pair r)
      (pair := pair r) (child := frame r) (parent := frame (r + 1))
      (count := 2 ^ (levels - (r + 1))) input b
    rw [signMergeNetwork_pairCount (Nat.lt_of_succ_le hr)] at h
    exact h.trans (ih (Nat.le_of_succ_le hr) input)

/-- The auxiliary suffix of every pair's literals has the original shared data. -/
theorem signMergeNetwork_pair_aux {levels aux r : ℕ} (frame : ℕ → ℕ) (pair : ℕ → ℕ → LayerSchedule)
    (hr : r < levels) (input : Fin (signMergeNetwork levels aux frame pair r).literalCount → Bool)
    (j : Fin (2 ^ (levels - (r + 1)))) (b : Fin aux) :
    let S := signMergeNetwork levels aux frame pair r
    signMergePairArguments (frame r) (2 ^ (levels - (r + 1))) (S.contents input S.depth) j.val
      (2 * frame r + b.val) =
      input ⟨2 ^ levels * frame 0 + b.val, by
        rw [signMergeNetwork_literalCount]
        exact Nat.add_lt_add_left b.isLt _⟩ := by
  intro S
  have hb : ¬ 2 * frame r + b.val < 2 * frame r := by omega
  rw [signMergePairArguments, ite_eq_right hb, Nat.add_sub_cancel_left,
    signMergeNetwork_pairCount hr]
  exact signMergeNetwork_aux frame pair r hr.le input b

end RelativizedClasses
