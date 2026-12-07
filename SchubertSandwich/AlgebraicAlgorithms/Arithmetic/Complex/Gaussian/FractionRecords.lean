import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionTerms
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleRouting

/-! # Contiguous records of three fixed-size Gaussian fraction words -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The center has real numerator, imaginary numerator, and positive denominator words. -/
def gaussianFractionRecordBits {q : ℕ} (a : GaussianFraction) : Fin (3 * 2 ^ q) → Bool :=
  (bitSource (2 ^ q)).packBlocks fun row : Fin 3 =>
    modularBit (gaussianFractionInputWord a (GaussianFraction.ofInt 0 0) row.val : Word q)

/-- One record field reads the designated numerator coordinate or shared denominator. -/
theorem gaussianFractionRecordBits_at {q : ℕ} (a : GaussianFraction) (row : Fin 3)
    (bit : Fin (2 ^ q)) :
    gaussianFractionRecordBits a ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩ =
      modularBit (gaussianFractionInputWord a (GaussianFraction.ofInt 0 0) row.val : Word
        q) bit := by
  simp only [gaussianFractionRecordBits, LayerSchedule.packBlocks, block_address_div row bit,
    block_address_mod row bit, dite_eq_left bit.isLt]

/-- Several records occupy contiguous blocks of the same width. -/
def gaussianFractionRecordsBits {q count : ℕ} (args : Fin count → GaussianFraction) :
    Fin (count * (3 * 2 ^ q)) → Bool :=
  (bitSource (3 * 2 ^ q)).packBlocks fun i => gaussianFractionRecordBits (args i)

/-- Read any designated field bit of a contiguous record. -/
theorem gaussianFractionRecordsBits_at {q count : ℕ} (args : Fin count → GaussianFraction)
    (slot : Fin count) (row : Fin 3) (bit : Fin (2 ^ q)) :
    (bitSource (count * (3 * 2 ^ q))).contents (gaussianFractionRecordsBits args) 0
      (slot.val * (3 * 2 ^ q) + (row.val * 2 ^ q + bit.val)) =
        modularBit (gaussianFractionInputWord (args slot) (GaussianFraction.ofInt 0 0) row.val
          : Word q) bit := by
  let i : Fin (3 * 2 ^ q) := ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩
  let j : Fin (count * (3 * 2 ^ q)) := ⟨slot.val * (3 * 2 ^ q) + i.val, block_address_lt slot i⟩
  change (bitSource _).contents _ 0 j.val = _
  rw [bitSource_contents]
  simp only [gaussianFractionRecordsBits, LayerSchedule.packBlocks, j, block_address_div slot i,
    block_address_mod slot i, dite_eq_left i.isLt]
  exact gaussianFractionRecordBits_at (args slot) row bit

end RelativizedClasses
