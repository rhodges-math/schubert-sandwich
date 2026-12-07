import SchubertSandwich.AlgebraicAlgorithms.Algebra.DyadicFloorSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordImport

/-! # Convert the rounded modular word to the requested sign and magnitude stream -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Floor onto the requested dyadic grid and return a sign and little-endian magnitude. -/
abbrev dyadicSignedOutputSchedule (q width precision : ℕ) : LayerSchedule :=
  (scaledFloorSchedule q width precision).routeInto (signedMagnitudeSchedule q) AddressedGate.copy

/-- The output is the exact sign and magnitude of the selected lower dyadic grid point. -/
theorem dyadicSignedOutputSchedule_eval {q width precision : ℕ}
    (hwidth : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (numerator : ℤ) (denominator : ℕ) (hden : 0 < denominator)
    (hdenBits : denominator ≤ 2 ^ width)
    (hnumBits : |(numerator : ℝ)| ≤ 2 ^ (width - precision)) (hprecision : precision ≤ width)
    (hresult : signedWordFits (2 ^ q) ⌊(2 : ℚ) ^ precision * ((numerator : ℚ) / denominator)⌋)
    (i : Fin (2 ^ q + 1)) :
    let z := ⌊(2 : ℚ) ^ precision * ((numerator : ℚ) / denominator)⌋
    (dyadicSignedOutputSchedule q width precision).circuit.eval
      (carryInputs (modularBit (numerator : Word q)) (modularBit (denominator : Word q))) i =
      signedInputBits (decide (z < 0)) (fun j => z.natAbs.testBit j.val) i := by
  intro z
  let S := scaledFloorSchedule q width precision
  let args := carryInputs (modularBit (numerator : Word q)) (modularBit (denominator : Word q))
  have hBits : (fun j : Fin (2 ^ q) => (AddressedGate.copy j.val).eval
      (S.contents args S.depth)) = modularBit (z : Word q) := by
    funext j
    rw [AddressedGate.eval]
    exact (S.eval_eq_contents args (show Fin S.resultCount from j)).symm.trans
      (scaledFloorSchedule_eval hwidth numerator denominator hden hdenBits hnumBits hprecision j)
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, hBits,
    ← LayerSchedule.eval_eq_contents]
  exact signedMagnitudeSchedule_eval z hresult i

end RelativizedClasses
