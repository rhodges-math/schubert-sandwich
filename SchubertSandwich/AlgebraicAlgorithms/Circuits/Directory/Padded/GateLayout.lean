import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padding.Gate
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padding.Budget
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.CutPlacement
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Arithmetic.ComparePlacement
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.LastFlagPair
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.FlaggedGateEmitter
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.EmitRegisterCode
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.PrependRegisterBit

/-! # The padded instruction writer isolates every call to the original directory -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- The fixed original descriptor and the exact linear-time flag extractor. -/
structure PaddedGateMachines (family : List Bool → LayerSchedule) where
  /-- The compact descriptor examined only for original wire addresses. -/
  original : RegisterTransform (parallelDirectoryAnswer fun shape => (family shape).circuit)
  /-- Both wire guards use the same finite scan to read their last digit. -/
  flag : RegisterTransform (fun bits => [bits.getLastD false])

namespace PaddedGateMachines

variable {family : List Bool → LayerSchedule}

/-- The range check has two borrowed histories and an independent flag group. -/
abbrev originalStart (m : PaddedGateMachines family) : ℕ :=
  12 + (lastFlagPairCount m.flag - 2)

/-- No work tapes beyond these fixed reservations are allocated by a query. -/
abbrev count (m : PaddedGateMachines family) : ℕ :=
  m.originalStart + (m.original.workCount + 2)

/-- The two packets and the source fields have fixed live locations. -/
abbrev live (m : PaddedGateMachines family) : Fin 12 ↪ Fin m.count :=
  tapeSlice 0 _ _ (by unfold count originalStart; omega)

private def cutCoordinates : Fin 4 ↪ Fin 12 :=
  ⟨fun i => ([2, 4, 6, 7] : List (Fin 12)).get i,
    List.nodup_iff_injective_get.mp (show ([2, 4, 6, 7] : List (Fin 12)).Nodup from by decide)⟩

/-- Keep the old low digits and the remaining high digits on separate tapes. -/
abbrev cutSlots (m : PaddedGateMachines family) := cutCoordinates.trans m.live

/-- The bounded low digit array is compared directly to the old width. -/
abbrev compareSlots (m : PaddedGateMachines family) :=
  (registerTriple (6 : Fin 12) 3 8 (by decide) (by decide) (by decide)).trans m.live

/-- History words originate at the cut and comparison destinations. -/
def historyCoordinates : Fin 2 ↪ Fin 12 :=
  registerPair 7 8 (by decide)

/-- Both guard histories are borrowed by the same checked flag program. -/
abbrev flagSlots (m : PaddedGateMachines family) : Fin (lastFlagPairCount m.flag) ↪ Fin m.count :=
  borrowTapes (historyCoordinates.trans m.live) 12 (by
    change m.originalStart ≤ m.count; unfold count; omega)
    (fun j => by
      change 0 + (historyCoordinates j).val < 12
      simpa only [Nat.zero_add] using (historyCoordinates j).isLt)

/-- Set exactly when the address has a nonzero digit above the cutoff. -/
abbrev highTag (m : PaddedGateMachines family) :=
  m.flagSlots (lastFlagPairLive m.flag 2)

/-- Set exactly when the padded low digits are strictly below the old width. -/
abbrev lowTag (m : PaddedGateMachines family) :=
  m.flagSlots (lastFlagPairLive m.flag 3)

/-- The original computation has its own reserved transform tapes. -/
abbrev originalSlots (m : PaddedGateMachines family) : Fin (m.original.workCount + 2) ↪ Fin
    m.count :=
  tapeSlice m.originalStart _ _ le_rfl

/-- Distinct live coordinates remain distinct in the full frame. -/
theorem live_ne (m : PaddedGateMachines family) {i j : Fin 12} (apart : i ≠ j) :
    m.live i ≠ m.live j := fun equal => apart (m.live.injective equal)

/-- Pair the original layer with the bounded low wire word. -/
abbrev addressPair (m : PaddedGateMachines family) :=
  (registerTriple (1 : Fin 12) 6 9 (by decide) (by decide) (by decide)).trans m.live

/-- Nest the compact gate request after its original shape. -/
abbrev dataPair (m : PaddedGateMachines family) :=
  (registerTriple (0 : Fin 12) 5 10 (by decide) (by decide) (by decide)).trans m.live

/-- Assemble and run the original compact packet after both guards succeed. -/
noncomputable def compactBranch (m : PaddedGateMachines family) : TM m.count :=
  seqTM (registerProgramTM [pairParkedRegistersTM m.addressPair,
      prependRegisterBitTM (m.live 9) (m.live 5),
      pairParkedRegistersTM m.dataPair,
      writeShortFieldTM m.original (m.live 10) (m.live 11) m.originalSlots])
    (emitRegisterCodeTM [] (m.live 11))

/-- Every out-of-range wire emits a constant without invoking the original descriptor. -/
noncomputable def branch (m : PaddedGateMachines family) (high low : Bool) : TM m.count :=
  if !high && low then m.compactBranch else emitOutputPrefixTM [false, false, false]

/-- The range guard is separate from the invocation of the original compact descriptor. -/
noncomputable def machine (m : PaddedGateMachines family) : TM m.count :=
  seqTM (seqTM (seqTM (embedWorkTM binaryCutTM m.cutSlots)
      (embedWorkTM (parkedBinaryScanTM compareAddressDigit false) m.compareSlots))
      (embedWorkTM (lastFlagPairTM m.flag) m.flagSlots))
    (registerFlagPairTM m.highTag m.lowTag m.branch)

end PaddedGateMachines

end RelativizedClasses
