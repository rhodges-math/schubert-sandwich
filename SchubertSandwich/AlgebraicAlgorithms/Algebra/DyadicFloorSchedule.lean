import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ParallelDivisionSize
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionEncoding

/-! # Exact rounding of a rational coefficient to a prescribed dyadic grid -/

namespace RelativizedClasses

open PolynomialSystems

/-- Shift the numerator by the scale exponent and keep the denominator. -/
def scaledFloorRoute (q precision wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then
    if precision ≤ wire then .copy (wire - precision) else .constant false
  else .copy wire

/-- Prepare the scaled dividend in a single layer and run the checked signed divider. -/
abbrev scaledFloorSchedule (q width precision : ℕ) : LayerSchedule :=
  (bitSource (2 * 2 ^ q)).routeInto (parallelDivisionSchedule q width)
    (scaledFloorRoute q precision)

private theorem scaledFloorRoute_packed {q : ℕ} (precision : ℕ)
    (a b : ZMod (2 ^ (2 ^ q))) :
    (fun i : Fin (2 * 2 ^ q) =>
      (scaledFloorRoute q precision i.val).eval
        ((bitSource (2 * 2 ^ q)).contents (carryInputs (modularBit a) (modularBit b)) 0)) =
      carryInputs (modularBit (a * 2 ^ precision)) (modularBit b) := by
  funext i
  unfold scaledFloorRoute
  by_cases hi : i.val < 2 ^ q
  · rw [ite_eq_left hi]
    simp only [carryInputs, dite_eq_left hi, modularBit_shift]
    by_cases hp : precision ≤ i.val
    · rw [ite_eq_left hp, AddressedGate.eval]
      simp only [hp, decide_true, Bool.true_and]
      let j : Fin (2 ^ q) := ⟨i.val - precision, (Nat.sub_le _ _).trans_lt hi⟩
      let k : Fin (2 * 2 ^ q) := ⟨j.val, by have hj := j.isLt; omega⟩
      change (bitSource _).contents (carryInputs (modularBit a) (modularBit b)) 0 k.val
        = modularBit a j
      rw [bitSource_contents]
      simp only [carryInputs, dite_eq_left (show k.val < 2 ^ q from j.isLt)]
      rfl
    · rw [ite_eq_right hp, AddressedGate.eval]
      simp only [hp, decide_false, Bool.false_and]
  · rw [ite_eq_right hi, AddressedGate.eval, bitSource_contents]
    simp only [carryInputs, dite_eq_right hi]

/-- The output is the signed integer numerator of the lower dyadic grid point. -/
theorem scaledFloorSchedule_eval {q width precision : ℕ}
    (hwidth : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (numerator : ℤ) (denominator : ℕ) (hden : 0 < denominator)
    (hdenBits : denominator ≤ 2 ^ width)
    (hnumBits : |(numerator : ℝ)| ≤ 2 ^ (width - precision)) (hprecision : precision ≤ width)
    (i : Fin (2 ^ q)) :
    (scaledFloorSchedule q width precision).circuit.eval
      (carryInputs (modularBit (numerator : ZMod (2 ^ (2 ^ q))))
        (modularBit (denominator : ZMod (2 ^ (2 ^ q))))) i =
    modularBit ((⌊(2 : ℚ) ^ precision * ((numerator : ℚ) / denominator)⌋ : ℤ) :
      ZMod (2 ^ (2 ^ q))) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change (parallelDivisionSchedule q width).contents
    (fun k : Fin (2 * 2 ^ q) => (scaledFloorRoute q precision k.val).eval
      ((bitSource (2 * 2 ^ q)).contents (carryInputs (modularBit (numerator : ZMod (2 ^ (2 ^ q))))
        (modularBit (denominator : ZMod (2 ^ (2 ^ q))))) 0)) (parallelDivisionSchedule q
          width).depth i.val = _
  rw [scaledFloorRoute_packed]
  let a := (2 : ℤ) ^ precision * numerator
  have ha : (a : ZMod (2 ^ (2 ^ q))) = (numerator : ZMod (2 ^ (2 ^ q))) * 2 ^ precision := by
    simp only [a, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_comm]
  have hmag : |(a : ℝ)| ≤ (2 : ℝ) ^ width := by
    rw [show (a : ℝ) = (2 : ℝ) ^ precision * (numerator : ℝ) by push_cast [a]; rfl,
      abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hnumBits (by positivity)).trans_eq ?_
    rw [← pow_add, Nat.add_sub_of_le hprecision]
  have h := parallelDivisionSchedule_eval hwidth a (denominator : ℤ) (by exact_mod_cast hden)
    (by simpa only [Int.natAbs_natCast] using hdenBits) hmag i
  let P := parallelDivisionSchedule q width
  let args : Fin P.literalCount → Bool := carryInputs
    (modularBit (a : ZMod (2 ^ (2 ^ q)))) (modularBit ((denominator : ℤ) : ZMod (2 ^ (2 ^ q))))
  have he : P.contents args P.depth i.val = modularBit ((a / denominator : ℤ) : ZMod (2 ^
    (2 ^ q))) i :=
    (P.eval_eq_contents args (show Fin P.resultCount from i)).symm.trans h
  dsimp only [args] at he
  rw [GaussianFraction.floor_scaled]
  simpa only [ha, Int.cast_natCast] using he

end RelativizedClasses
