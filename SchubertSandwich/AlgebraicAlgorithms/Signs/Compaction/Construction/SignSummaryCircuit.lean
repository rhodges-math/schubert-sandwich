import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignSummaryFlags
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelSignVariation
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Append two packed sign summaries using two modular additions -/

namespace RelativizedClasses

open PolynomialSystems Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A present, first, or last flag. Absent records have all three flags false. -/
def signSummaryField {R : Type*} : SignSummary R → Fin 3 → Bool
  | .empty, _ => false
  | .run f l _, i => if i.val = 0 then true else if i.val = 1 then f else l

/-- Record the count first and the three flags after it. -/
def signSummaryBits {q : ℕ} (r : SignSummary (Word q)) (i : Fin (2 ^ q + 3)) : Bool :=
  if h : i.val < 2 ^ q then modularBit r.count ⟨i.val, h⟩
  else signSummaryField r ⟨i.val - 2 ^ q, by omega⟩

/-- Route the two presence/first/last triples to the four-layer flag circuit. -/
def signSummaryLoadFlags (q wire : ℕ) : AddressedGate :=
  .copy (wire / 3 * (2 ^ q + 3) + (2 ^ q + wire % 3))

/-- Carry the two adjacent count fields, omitting the three flags between them. -/
def signSummaryLoadCounts (q wire : ℕ) : AddressedGate :=
  .copy (if wire < 2 ^ q then wire else wire + 3)

/-- Produce the three output flags and the crossing flag while carrying both counts. -/
abbrev signSummaryFlagFrame (q : ℕ) : LayerSchedule :=
  (bitSource (2 * (2 ^ q + 3))).routeInto (signSummaryFlagSchedule.carryAlong (2 * 2 ^ q))
    (signSummaryFlagSchedule.carryRoute (signSummaryLoadFlags q) (signSummaryLoadCounts q))

/-- Sum the two counts, keeping all four flags. -/
abbrev signSummarySumFrame (q : ℕ) : LayerSchedule :=
  let A := carryAdderSchedule q
  (signSummaryFlagFrame q).routeInto (A.carryAlong 4)
    (A.carryRoute (fun wire => .copy (signSummaryFlagSchedule.width + wire)) AddressedGate.copy)

/-- The crossing is loaded as the low bit of the second operand. -/
def signSummaryCrossingOperand (q wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then .copy wire
  else if wire = 2 ^ q then .copy ((carryAdderSchedule q).width + 3)
  else .constant false

/-- Add the crossing and keep the final three flags. -/
abbrev signSummaryCrossingFrame (q : ℕ) : LayerSchedule :=
  let A := carryAdderSchedule q
  (signSummarySumFrame q).routeInto (A.carryAlong 3)
    (A.carryRoute (signSummaryCrossingOperand q) (fun wire => .copy (A.width + wire)))

/-- Pack the adjusted count and the final three flags. -/
def signSummaryOutputRoute (q wire : ℕ) : AddressedGate :=
  .copy (if wire < 2 ^ q then wire else (carryAdderSchedule q).width + (wire - 2 ^ q))

/-- One exact modular append operation is used in each balanced tree node. -/
abbrev signSummaryAppendSchedule (q : ℕ) : LayerSchedule :=
  (signSummaryCrossingFrame q).routeInto (bitSource (2 ^ q + 3)) (signSummaryOutputRoute q)

/-- The append reads only short arithmetic and the four fixed Boolean flag layers. -/
theorem signSummaryAppendDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => signSummaryAppendSchedule (q x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let count := c 2 |>.mul n
  let input := c 2 |>.mul (n.add (c 3))
  let A := carryAdderDirectory hq
  have ff : LayerDirectory (fun x => signSummaryFlagFrame (q x)) := by
    apply (LayerDirectory.source input).routeCarryAlong signSummaryFlagDirectory count
    · intro shape layer wire hs _ hw
      let w := n.comp hs
      exact .copy ((((hw.div (c 3)).mul (w.add (c 3))).add (w.add (hw.mod (c 3)))))
    · intro shape layer wire hs _ hw
      exact .copy (DirectoryNat.branch (hw.lt (n.comp hs)) hw (hw.add (c 3)))
  have sf : LayerDirectory (fun x => signSummarySumFrame (q x)) := by
    apply ff.routeCarryAlong A (c 4)
    · intro shape layer wire hs _ hw
      exact .copy ((c 10).add hw)
    · intro shape layer wire hs _ hw
      exact .copy hw
  have cf : LayerDirectory (fun x => signSummaryCrossingFrame (q x)) := by
    apply sf.routeCarryAlong A (c 3)
    · intro shape layer wire hs _ hw
      let w := n.comp hs
      exact .branch (hw.lt w) (.copy hw)
        (.branch (hw.eq w) (.copy ((A.width.comp hs).add (c 3))) (DirectoryGate.constant false))
    · intro shape layer wire hs _ hw
      exact .copy ((A.width.comp hs).add hw)
  apply cf.routeInto (LayerDirectory.source (n.add (c 3)))
  intro shape layer wire hs _ hw
  let w := n.comp hs
  exact .copy (DirectoryNat.branch (hw.lt w) hw ((A.width.comp hs).add (hw.sub w)))

end RelativizedClasses
