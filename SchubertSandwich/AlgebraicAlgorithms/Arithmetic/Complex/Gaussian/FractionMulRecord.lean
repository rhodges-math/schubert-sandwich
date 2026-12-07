import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionRecords
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.WordOperations

/-! # The three-word fraction representation for composing arithmetic stages -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Each binary fraction operation reads two three-word fraction records. -/
theorem gaussianFractionLiteralCount (q : ℕ) (op : GaussianFractionOperation) :
    (gaussianFractionSchedule q op).literalCount = 2 * (3 * 2 ^ q) := by
  change 6 * 2 ^ q = _
  omega

private theorem gaussianFractionFirstWord (x y : GaussianFraction) (slot : Fin 3) :
    gaussianFractionInputWord x y slot.val =
      gaussianFractionInputWord x (GaussianFraction.ofInt 0 0) slot.val := by
  fin_cases slot <;> rfl

private theorem gaussianFractionSecondWord (x y : GaussianFraction) (slot : Fin 3) :
    gaussianFractionInputWord x y (3 + slot.val) =
      gaussianFractionInputWord y (GaussianFraction.ofInt 0 0) slot.val := by
  fin_cases slot <;> rfl

/-- Loading contiguous input records is the same as loading the two fraction arguments. -/
theorem gaussianFractionPairInputs {q : ℕ} (op : GaussianFractionOperation) (x y
    : GaussianFraction) :
    binaryBitInputs (gaussianFractionLiteralCount q op) (gaussianFractionRecordBits x)
      (gaussianFractionRecordBits y) = gaussianFractionInputs x y := by
  funext j
  let n := 2 ^ q
  let i : Fin (6 * n) := j
  obtain ⟨slot, bit, hi⟩ := exists_block_address i
  have hread : gaussianFractionInputs x y j = modularBit (gaussianFractionInputWord x y slot.val
    : Word q) bit := by
    have h := gaussianFractionSource_read x y slot.val bit
    change (bitSource (6 * n)).contents (gaussianFractionInputs x y) 0 (slot.val * n + bit.val)
      = _ at h
    rw [← hi, bitSource_contents (gaussianFractionInputs x y) i] at h
    exact h
  rw [hread]
  simp only [binaryBitInputs, carryInputs, Fin.val_cast]
  have hj : j.val = slot.val * n + bit.val := hi
  let H (k : Fin 3) := k.val * n + bit.val
  by_cases h : slot.val < 3
  · let s : Fin 3 := slot.castLT h
    have hs : j.val < 3 * n := hj ▸ block_address_lt s bit
    rw [dite_eq_left hs]
    have e : (⟨j.val, hs⟩ : Fin (3 * n)) = ⟨H s, block_address_lt s bit⟩ := Fin.ext hj
    rw [e, gaussianFractionRecordBits_at]
    exact congrArg (fun z : ℤ => modularBit (z : Word q) bit) (gaussianFractionFirstWord x y s).symm
  · let s : Fin 3 := ⟨slot.val - 3, by have h := slot.isLt; omega⟩
    have hs : slot.val = 3 + s.val := by change slot.val = 3 + (slot.val - 3); omega
    have hj' : j.val = 3 * n + H s := by rw [hj, hs, Nat.add_mul]; dsimp only [H]; omega
    have hn : ¬ j.val < 3 * n := by omega
    rw [dite_eq_right hn]
    have e : (⟨j.val - 3 * n, by have h := j.isLt; omega⟩ : Fin (3 * n)) =
        ⟨H s, block_address_lt s bit⟩ := Fin.ext (by change j.val - 3 * n = H s; omega)
    rw [e, gaussianFractionRecordBits_at, hs]
    exact congrArg (fun z : ℤ => modularBit (z : Word q) bit) (gaussianFractionSecondWord x
      y s).symm

/-- Each arithmetic operation produces an ordinary contiguous fraction record. -/
theorem gaussianFractionRecord_eval {q : ℕ} (hq : 3 ≤ 2 ^ q) (op : GaussianFractionOperation)
    (x y : GaussianFraction) (hn : op = .reciprocal → 0 < x.squaredNumeratorNorm)
    (j : Fin (3 * 2 ^ q)) :
    let result := match op with | .add => x.add y | .mul => x.mul y | .reciprocal => x.inv
    (gaussianFractionSchedule q op).circuit.eval
      (binaryBitInputs (gaussianFractionLiteralCount q op) (gaussianFractionRecordBits x)
        (gaussianFractionRecordBits y)) j = gaussianFractionRecordBits result j := by
  intro result
  obtain ⟨slot, bit, h⟩ := exists_block_address j
  have he : j = ⟨slot.val * 2 ^ q + bit.val, block_address_lt slot bit⟩ := Fin.ext h
  rw [gaussianFractionPairInputs, he, gaussianFractionRecordBits_at]
  exact (gaussianFractionSchedule_eval hq op x y hn slot bit).trans
    (congrArg (fun z : ℤ => modularBit (z : Word q) bit) (gaussianFractionFirstWord result y slot))

end RelativizedClasses
