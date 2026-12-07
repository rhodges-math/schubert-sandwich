import SchubertSandwich.LinearProgramming.Words.Basic
import Mathlib.Data.ZMod.Basic

/-! # The finite ring of fixed-width words -/

namespace RelativizedClasses

open LinearProgramming

/-- Read a residue in the ring of width W as exactly W little-endian bits. -/
def modularWord (W : ℕ) (a : ZMod (2 ^ W)) : List Bool := Nat.toBitsLE W a.val

/-- Reading an integer cast to the word ring is exactly two's-complement encoding. -/
theorem modularWord_intCast (W : ℕ) (a : ℤ) : modularWord W (a : ZMod (2 ^ W)) = word W a := by
  let : NeZero (2 ^ W : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  unfold modularWord word
  congr 1
  apply Nat.cast_inj (R := ℤ).mp
  rw [residue_cast, ZMod.val_intCast, Nat.cast_pow, Nat.cast_ofNat]

end RelativizedClasses
