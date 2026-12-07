import SchubertSandwich.Paper.ConditionalDecoder.TargetScoreMachine
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision
import SchubertSandwich.Paper.ConditionalTargetDecoding
import SchubertSandwich.LinearProgramming.Vectors.Loop

/-! # Compact rounds for finding the record containing a table address -/

namespace Sandwich

open Complexity Encodings RelativizedClasses LinearProgramming

/-- The fixed-width walk stores its found flag, starting position, and record number. -/
def recordWalkWord (width : ℕ) (found : Bool) (start rec : List Bool) : List Bool :=
  found :: (fitTo width start ++ fitTo width rec)

/-- The starting position occupies the first data block after the flag. -/
def recordWalkStart (width : ℕ) (state : List Bool) : List Bool :=
  (state.drop 1).take width

/-- The record number occupies the second data block after the flag. -/
def recordWalkIndex (width : ℕ) (state : List Bool) : List Bool :=
  (state.drop (1 + width)).take width

end Sandwich
