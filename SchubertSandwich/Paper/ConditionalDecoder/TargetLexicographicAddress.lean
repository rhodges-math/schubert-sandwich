import SchubertSandwich.Paper.ConditionalDecoder.TargetMachineGraph
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.DirectoryNatArithmetic
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision
import SchubertSandwich.Paper.ConditionalDecoder.TargetMachinePivot
import SchubertSandwich.Paper.ConditionalDecoder.RecordDegreeWords
import SchubertSandwich.Paper.ConditionalDecoder.RoundingPairWords
import SchubertSandwich.Encodings.BitstringListRead
import SchubertSandwich.Paper.ConditionalDecoder.RecordWalkVerified
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PhasedRecordWords
import Complexitylib.Classes.P.Cobham.Internal.Reverse
import SchubertSandwich.Paper.ConditionalTargetSelection
import Complexitylib.Classes.P.NatCodes

/-! # The hardwired oracle circuit uses the paper's lexicographic address order -/

namespace Sandwich

open Complexity

/-- Reversal converts the fixed-length lexicographic address to its little-endian numeral. -/
theorem targetAddress_reverse_eq {ell : ℕ} (r : Fin (2 ^ ell)) :
    (List.ofFn (targetAddress r)).reverse = Nat.toBitsLE ell r.val := by
  apply List.ext_getElem
  · simp [Nat.length_toBitsLE]
  · intro i hi _
    simp only [List.getElem_reverse, List.getElem_ofFn, toBitsLE_eq_map_range, List.getElem_map,
      List.getElem_range, List.length_ofFn, targetAddress, ← Nat.testBit_eq_decide_div_mod_eq]
    have hi' : i < ell := by simpa only [List.length_reverse, List.length_ofFn] using hi
    have h : ell - 1 - (ell - 1 - i) = i := by omega
    rw [h]

end Sandwich
