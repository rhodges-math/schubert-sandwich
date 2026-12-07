import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedNormalized
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Power
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Leaf.Core
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.Core
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.Pair
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignTensor.Cramer
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernarySturm

/-! # Compact wiring for the one-test sign recovery packets -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The first occupied slot is the high digit of the mixed-radix address. -/
def recoveryLeafKey (m D leaf power : ℕ) : ℕ :=
  if leaf < m ∧ power ≠ 0 then (2 * leaf + power) * (2 * m + 1) ^ (sparseSturmSupport D - 1) else 0

/-- The key of a designated leaf and exponent is computable in polynomial time. -/
theorem recoveryLeafKey_directory {m D leaf power : List Bool → ℕ} (hm : DirectoryNat m)
    (hD : DirectoryNat D)
    (hl : DirectoryNat leaf) (he : DirectoryNat power) :
    DirectoryNat (fun x => recoveryLeafKey (m x) (D x) (leaf x) (power x)) := by
  let two := DirectoryNat.constant 2
  let base := (two.mul hm).add (.constant 1)
  let tail := base.powUnary ((sparseSturmSupport_unary hD).sub (.const 1))
  exact .branch ((hl.lt hm).and (he.eq (.constant 0)).not) (((two.mul hl).add he).mul tail)
    (.constant 0)

/-- The fixed ternary query matrix has one negative entry, with identity padding. -/
def recoveryLeafMatrixBit (q wire : ℕ) : Bool :=
  let n := 2 ^ q
  let row := wire / n / n
  let col := (wire / n) % n
  let bit := wire % n
  if row < 3 ∧ col < 3 then
    if row = 1 ∧ col = 0 then true else decide ((row = 0 ∨ col ≠ 1) ∧ bit = 0)
  else decide (row = col ∧ bit = 0)

/-- An addressed bit of the fixed leaf matrix is decidable in polynomial time in the compact word
parameters. -/
theorem recoveryLeafMatrixBit_directory {q wire : List Bool → ℕ} (hq : UnaryFn q)
    (hw : DirectoryNat wire) :
    FPPred (fun x => recoveryLeafMatrixBit (q x) (wire x) = true) := by
  let n := DirectoryNat.twoPow hq
  let row := (hw.div n).div n
  let col := (hw.div n).mod n
  let bit := hw.mod n
  let c := DirectoryNat.constant
  let inside := (row.lt (c 3)).and (col.lt (c 3))
  have h := (((row.eq (c 1)).and (col.eq (c 0))).or
    (((row.eq (c 0)).or ((col.eq (c 1)).not)).and (bit.eq (c 0))))
  refine ((inside.and h).or (inside.not.and ((row.eq col).and (bit.eq (c 0))))).of_iff (fun x => ?_)
  dsimp only [recoveryLeafMatrixBit]
  split_ifs <;> simp_all

/-- Each candidate pattern supplies presence followed by the positive and zero flags. -/
def recoveryLeafCandidateBit (row bit : ℕ) : Bool :=
  decide (bit = 0 ∨ (bit = 1 ∧ row = 2) ∨ (bit = 2 ∧ row = 1))

/-- Pack the fixed matrix, three right-hand-side words, then the raw pattern flags. -/
def recoveryLeafInputGate (q m D leaf wordStart wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let payload := matrixBitWidth q + n * n
  let power := (wire - matrixBitWidth q) / n
  let bit := (wire - matrixBitWidth q) % n
  let inside := wire - payload
  if wire < matrixBitWidth q then .constant (recoveryLeafMatrixBit q wire)
  else if wire < payload then
    if power < 3 then .copy (wordStart + (recoveryLeafKey m D leaf power * n + bit)) else
      .constant false
  else if inside < n * 3 then .constant (recoveryLeafCandidateBit (inside / 3) (inside % 3))
  else .constant false

/-- The gate loading a leaf's matrix, sparse moment and payload bits is polynomial-time
addressable. -/
theorem recoveryLeafInputGate_directory {q m D leaf wordStart wire : List Bool → ℕ}
    (hq : UnaryFn q) (hm : DirectoryNat m) (hD : DirectoryNat D) (hl : DirectoryNat leaf)
    (hs : DirectoryNat wordStart) (hw : DirectoryNat wire) :
    DirectoryGate (fun x => recoveryLeafInputGate (q x) (m x) (D x) (leaf x) (wordStart x)
      (wire x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let matrix := (n.mul n).mul n
  let payload := matrix.add (n.mul n)
  let power := (hw.sub matrix).div n
  let bit := (hw.sub matrix).mod n
  let inside := hw.sub payload
  let slot := inside.div (c 3)
  let flag := inside.mod (c 3)
  let bits := (flag.eq (c 0)).or (((flag.eq (c 1)).and (slot.eq (c 2))).or
    ((flag.eq (c 2)).and (slot.eq (c 1))))
  exact .branch (hw.lt matrix) (.test (recoveryLeafMatrixBit_directory hq hw))
    (.branch (hw.lt payload)
      (.branch (power.lt (c 3)) (.copy (hs.add (((recoveryLeafKey_directory hm hD hl power).mul
        n).add bit)))
        (.constant false))
      (.branch (inside.lt (n.mul (c 3))) (.test bits) (.constant false)))

/-- One packet stores the complete padded patterns and then the padded queries. -/
abbrev recoveryLeafPacketWidth (slots : ℕ) : ℕ := slots * 3 + slots * 3

/-- Select the three leaf records with nonzero Cramer flags and gather their payloads. -/
abbrev recoveryLeafGather (q : ℕ) : LayerSchedule :=
  flaggedPayloadGather (signCramerFlags q 3) q 3

/-- Stable compaction ranks the realized signs. The same ranks use the first powers. -/
def recoveryLeafPacketGate (slots wire : ℕ) : AddressedGate :=
  let query := slots * 3 ≤ wire
  let inside := if query then wire - slots * 3 else wire
  let rank := inside / 3
  let flag := inside % 3
  if rank < 3 then
    if query then
      if flag = 0 ∨ rank = flag then .copy (rank * 3) else .constant false
    else .copy inside
  else .constant false

/-- The gate packing a selected leaf record into the child layout is computable in polynomial
time. -/
theorem recoveryLeafPacketGate_directory {slots wire : List Bool → ℕ} (hS : DirectoryNat slots)
    (hw : DirectoryNat wire) :
    DirectoryGate (fun x => recoveryLeafPacketGate (slots x) (wire x)) := by
  let c := DirectoryNat.constant
  let split := hS.mul (c 3)
  let query := split.le hw
  let inside := DirectoryNat.branch query (hw.sub split) hw
  let rank := inside.div (c 3)
  let flag := inside.mod (c 3)
  exact .branch (rank.lt (c 3))
    (.branch query (.branch ((flag.eq (c 0)).or (rank.eq flag)) (.copy (rank.mul (c 3)))
      (.constant false))
      (.copy inside)) (.constant false)

/-- One independent circuit recovers and compacts the signs of one test. -/
abbrev recoveryLeafWorker (q slots : ℕ) : LayerSchedule :=
  (recoveryLeafGather q).routeInto (bitSource (recoveryLeafPacketWidth slots))
    (recoveryLeafPacketGate slots)

/-- The leaf solve-and-pack circuit has a polynomial-time directory given its word exponent and slot
count. -/
theorem recoveryLeafWorker_directory {q slots : List Bool → ℕ} (hq : UnaryFn q)
    (hs : DirectoryNat slots) :
    LayerDirectory (fun x => recoveryLeafWorker (q x) (slots x)) := by
  let c := DirectoryNat.constant 3
  let gather := flaggedPayloadGatherDirectory (signCramerFlagsDirectory hq c) hq c
  exact gather.routeInto (LayerDirectory.source ((hs.mul c).add (hs.mul c)))
    (fun hf _ hw => recoveryLeafPacketGate_directory (hs.comp hf) hw)

/-- Decode a leaf's ordinal and internal literal wire. -/
def recoveryLeafBankGate (q slots m D wordStart wire : ℕ) : AddressedGate :=
  let worker := recoveryLeafWorker q slots
  recoveryLeafInputGate q m D (wire / worker.width) wordStart (wire % worker.width)

/-- A gate loading one of the parallel leaf circuits is polynomial-time computable from the compact
chart fields. -/
theorem recoveryLeafBankGate_directory {q slots m D wordStart wire : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat slots) (hm : DirectoryNat m) (hD : DirectoryNat D)
    (hs : DirectoryNat wordStart) (hw : DirectoryNat wire) :
    DirectoryGate (fun x => recoveryLeafBankGate (q x) (slots x) (m x) (D x) (wordStart x)
      (wire x)) :=
  let width := (recoveryLeafWorker_directory hq hc).width
  recoveryLeafInputGate_directory hq hm hD (hw.div width) hs (hw.mod width)

/-- Gather compact leaf packets without the private workspace of each circuit. -/
def recoveryLeafBankGather (q slots wire : ℕ) : AddressedGate :=
  let width := recoveryLeafPacketWidth slots
  .copy (wire / width * (recoveryLeafWorker q slots).width + wire % width)

/-- The gate gathering the leaf circuit outputs into adjacent child packets is polynomial-time
addressable. -/
theorem recoveryLeafBankGather_directory {q slots wire : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat slots) (hw : DirectoryNat wire) :
    DirectoryGate (fun x => recoveryLeafBankGather (q x) (slots x) (wire x)) := by
  let p := hs.mul (.constant 3)
  let width := p.add p
  exact .copy (((hw.div width).mul (recoveryLeafWorker_directory hq hs).width).add (hw.mod width))

/-- Build every leaf simultaneously and retain the common Tarski word source for later levels. -/
def recoveryLeafSchedule (source : LayerSchedule) (q D levels slots m wordStart : ℕ)
    : LayerSchedule :=
  let bank := (recoveryLeafWorker q slots).replicate (2 ^ levels)
  let core := source.routeInto (bank.carryAlong source.width)
    (bank.carryRoute (recoveryLeafBankGate q slots m D wordStart) AddressedGate.copy)
  sturmPackedOutput core (2 ^ levels * recoveryLeafPacketWidth slots) bank.width source.width
    (recoveryLeafBankGather q slots)

/-- The complete bank of recovery leaves has a polynomial-time directory. -/
theorem recoveryLeafSchedule_directory {source : List Bool → LayerSchedule} {q D levels slots m
    wordStart : List Bool → ℕ}
    (hs : LayerDirectory source) (hq : UnaryFn q) (hD : DirectoryNat D) (hl : UnaryFn levels)
    (hc : DirectoryNat slots) (hm : DirectoryNat m) (hw : DirectoryNat wordStart) :
    LayerDirectory (fun x => recoveryLeafSchedule (source x) (q x) (D x) (levels x) (slots x) (m x)
      (wordStart x)) := by
  let count := DirectoryNat.twoPow hl
  let p := hc.mul (.constant 3)
  let bank := (recoveryLeafWorker_directory hq hc).replicate count
  have core := hs.routeCarryAlong bank hs.width
    (core := fun x => recoveryLeafBankGate (q x) (slots x) (m x) (D x) (wordStart x))
    (hold := fun _ => AddressedGate.copy)
    (fun hf _ hi => recoveryLeafBankGate_directory (hq.comp hf) (hc.comp hf) (hm.comp hf)
      (hD.comp hf)
      (hw.comp hf) hi)
    (fun _ _ hi => DirectoryGate.copy hi)
  exact sturmPackedOutputDirectory core (count.mul (p.add p)) bank.width hs.width
    (fun hf _ hi => recoveryLeafBankGather_directory (hq.comp hf) (hc.comp hf) hi)

/-- The leaf schedule keeps the original source registers after the packed leaf outputs. -/
theorem recoveryLeafSchedule_retained (source : LayerSchedule) (q D levels slots m wordStart : ℕ)
    (input : Fin source.literalCount → Bool) (k : ℕ) :
    let S := recoveryLeafSchedule source q D levels slots m wordStart
    S.contents input S.depth (2 ^ levels * recoveryLeafPacketWidth slots + k) = source.contents
      input source.depth k := by
  intro S
  let bank := (recoveryLeafWorker q slots).replicate (2 ^ levels)
  let gate := recoveryLeafBankGate q slots m D wordStart
  let A := source.routeInto (bank.carryAlong source.width) (bank.carryRoute gate AddressedGate.copy)
  calc
    _ = (if k < source.width then A.contents input A.depth (bank.width + k) else false) :=
      sturmPackedOutput_keep A (2 ^ levels * recoveryLeafPacketWidth slots) bank.width source.width
        (recoveryLeafBankGather q slots) input k
    _ = _ := by
      by_cases hk : k < source.width
      · rw [ite_eq_left hk]
        exact sturmCarryAll_retained source bank gate input k
      · rw [ite_eq_right hk]
        exact (contents_zero_outside source input _ k hk).symm

end RelativizedClasses
