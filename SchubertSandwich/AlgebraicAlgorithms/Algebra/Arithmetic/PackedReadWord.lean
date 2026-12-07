import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames
import Init.Data.BitVec.Lemmas

/-! # A whole modular word recovered from its indexed register bits -/

namespace RelativizedClasses

/-- The bit list from a register prefix is stored low-order bit first. -/
def packedReadWord {w : ℕ} (read : Fin w → Bool) : ZMod (2 ^ w) :=
  (BitVec.ofBoolListLE (List.ofFn read)).toNat

/-- Reading a bit after packing a fixed bit vector recovers its original value. -/
theorem modularBit_packedReadWord {w : ℕ} (read : Fin w → Bool) (i : Fin w) :
    modularBit (packedReadWord read) i = read i := by
  rw [packedReadWord, modularBit_natCast]
  change (BitVec.ofBoolListLE (List.ofFn read)).getLsbD i.val = read i
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem (List.ofFn read) false
      (by simpa only [List.length_ofFn] using i.isLt),
    List.getElem_ofFn]

end RelativizedClasses
