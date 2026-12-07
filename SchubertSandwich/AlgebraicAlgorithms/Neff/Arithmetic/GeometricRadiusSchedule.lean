import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.RealFractionConstants
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionPowerSched
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairReadout

/-! # The exact geometric radii used by Neff's quadrature -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- Produce one power of the ratio (D+1)/D. -/
abbrev geometricRadiusPower (q depth denominator step : ℕ) : LayerSchedule :=
  (realFractionConstantSchedule q (denominator + 1) denominator).routeInto
    (gaussianFractionPowerSchedule q depth step) AddressedGate.copy

/-- Pair the power of the positive ratio with the dyadic starting radius. -/
abbrev geometricRadiusBank (q depth denominator precision step : ℕ) : LayerSchedule :=
  (realFractionConstantSchedule q 1 (2 ^ precision)).parallelPair
    (geometricRadiusPower q depth denominator step)

/-- Both factors are exact rational constants given by the compact shape. -/
abbrev fractionGeometricRadiusSchedule (q depth denominator precision step : ℕ) : LayerSchedule :=
  (geometricRadiusBank q depth denominator precision step).routeInto
    (gaussianFractionSchedule q .mul) AddressedGate.copy

private theorem geometricRadiusPower_eval {q depth denominator step : ℕ} (hq : 3 ≤ 2 ^ q)
    (hstep : step ≤ 2 ^ depth) (hd : 0 < denominator) (input : Fin 0 → Bool) (i : Fin (F q)) :
    (geometricRadiusPower q depth denominator step).circuit.eval input i =
      gaussianFractionRecordBits
        ((GaussianFraction.realQuotient ((denominator : ℤ) + 1) denominator hd).pow step) i := by
  let A := realFractionConstantSchedule q (denominator + 1) denominator
  let P := gaussianFractionPowerSchedule q depth step
  let b := GaussianFraction.realQuotient ((denominator + 1 : ℕ) : ℤ) denominator hd
  have load : (fun j : Fin P.literalCount => (AddressedGate.copy j.val).eval (A.contents
    input A.depth)) =
      gaussianFractionRecordBits b := by
    funext j
    rw [AddressedGate.eval, ← A.eval_eq_contents input (show Fin A.resultCount from j)]
    exact realFractionConstantSchedule_eval hd input j
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change P.contents _ P.depth i.val = _
  rw [load, ← P.eval_eq_contents]
  have e : b = GaussianFraction.realQuotient ((denominator : ℤ) + 1) denominator hd := by simp [b]
  rw [← e]
  exact gaussianFractionPowerSchedule_eval hq hstep b i

/-- The generated fraction is the exact geometric radius before any contour integration. -/
theorem fractionGeometricRadiusSchedule_eval {q depth denominator precision step : ℕ}
    (hq : 3 ≤ 2 ^ q)
    (hs : step ≤ 2 ^ depth) (hd : 0 < denominator) (input : Fin 0 → Bool) (i : Fin (F q)) :
    (fractionGeometricRadiusSchedule q depth denominator precision step).circuit.eval input i =
      gaussianFractionRecordBits (fractionGeometricRadius denominator hd precision step) i := by
  let A := realFractionConstantSchedule q 1 (2 ^ precision)
  let B := geometricRadiusPower q depth denominator step
  let C := gaussianFractionSchedule q .mul
  let a := GaussianFraction.realQuotient 1 (2 ^ precision) (Nat.two_pow_pos _)
  let b := (GaussianFraction.realQuotient ((denominator : ℤ) + 1) denominator hd).pow step
  have load : (fun j : Fin C.literalCount => (AddressedGate.copy j.val).eval
      ((A.parallelPair B).contents input (A.parallelPair B).depth)) =
      binaryBitInputs (gaussianFractionLiteralCount q .mul) (gaussianFractionRecordBits a)
        (gaussianFractionRecordBits b) := by
    have h := LayerSchedule.parallelPair_load (A := A) (B := B) rfl rfl input _ _
      (realFractionConstantSchedule_eval (Nat.two_pow_pos _) input) (geometricRadiusPower_eval
        hq hs hd input)
    funext j
    have hj : j.val < 2 * A.resultCount := (Fin.cast (gaussianFractionLiteralCount q .mul) j).isLt
    exact congrFun h ⟨j.val, hj⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change C.contents _ C.depth i.val = _
  rw [load, ← C.eval_eq_contents]
  exact gaussianFractionRecord_eval hq .mul a b (fun h => by cases h) i

/-- Both constants and the balanced power have compact indexed descriptions. -/
theorem fractionGeometricRadiusDirectory {q depth denominator precision step : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn depth) (hd : DirectoryNat denominator)
    (hp : DirectoryNat precision) (hs : DirectoryNat step) :
    LayerDirectory (fun x => fractionGeometricRadiusSchedule
      (q x) (depth x) (denominator x) (precision x) (step x)) := by
  let c := DirectoryNat.constant
  let ratio := realFractionConstantDirectory hq (hd.add (c 1)) hd
  let powder := ratio.routeInto (gaussianFractionPowerDirectory hq ht hs) (route := fun _ =>
    AddressedGate.copy) (fun {_shape _layer _wire} _ _ h => DirectoryGate.copy h)
  let pair := (realDyadicUnitDirectory hq hp).parallelPair powder
  exact pair.routeInto (gaussianFractionDirectory hq .mul) (fun {_shape _layer _wire} _ _ h =>
    .copy h)

end RelativizedClasses