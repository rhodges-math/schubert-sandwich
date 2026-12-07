import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.MachinSeriesSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionMulRecord
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairReadout

/-! # The two signed rational sums in the Machin normalization -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- Write both finite arctangent sums in independent blocks. -/
abbrev machinPiBank (q depth terms : ℕ) : LayerSchedule :=
  (machinSeriesSchedule q depth 5 16 terms).parallelPair
    (machinSeriesSchedule q depth 239 (-4) terms)

/-- Add the positive and negative sums in the common Gaussian fraction representation. -/
abbrev machinPiSchedule (q depth terms : ℕ) : LayerSchedule :=
  (machinPiBank q depth terms).routeInto (gaussianFractionSchedule q .add) AddressedGate.copy

/-- The exact output is the finite rational Machin approximation used in the contour moment. -/
theorem machinPiSchedule_eval {q t terms : ℕ} (hq : 3 ≤ 2 ^ q) (ht : t ≤ q) (hW : 2 * terms
    + 1 < 2 ^ q)
    (input : Fin 0 → Bool) (bit : Fin (F q)) :
    (machinPiSchedule q t terms).circuit.eval input bit =
      gaussianFractionRecordBits (machinPiFraction terms t) bit := by
  let A := machinSeriesSchedule q t 5 16 terms
  let B := machinSeriesSchedule q t 239 (-4) terms
  let S := machinPiBank q t terms
  let G := gaussianFractionSchedule q .add
  let a := machinFractionSum 5 (by decide) 16 terms t
  let b := machinFractionSum 239 (by decide) (-4) terms t
  have load : (fun i : Fin G.literalCount => (AddressedGate.copy i.val).eval
      (S.contents input S.depth)) =
      binaryBitInputs (gaussianFractionLiteralCount q .add) (gaussianFractionRecordBits a)
        (gaussianFractionRecordBits b) := by
    have read := LayerSchedule.parallelPair_load (A := A) (B := B) rfl rfl input
      (gaussianFractionRecordBits (q := q) a) (gaussianFractionRecordBits (q := q) b)
      (machinSeriesSchedule_eval ht hW 5 (by decide) 16 input)
      (machinSeriesSchedule_eval ht hW 239 (by decide) (-4) input)
    exact funext (fun i => congrFun read (i.cast (gaussianFractionLiteralCount q .add)))
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change G.contents _ G.depth bit.val = _
  rw [load, ← G.eval_eq_contents]
  exact gaussianFractionRecord_eval hq .add a b (fun h => by cases h) bit

/-- Fixed constants in the two banks require no extra input literals. -/
theorem machinPiDirectory {q depth terms : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn depth)
    (hs : DirectoryNat terms) : LayerDirectory (fun x => machinPiSchedule (q x) (depth x)
      (terms x)) := by
  let c := DirectoryNat.constant
  let A := machinSeriesDirectory hq ht (c 5) hs 16
  let B := machinSeriesDirectory hq ht (c 239) hs (-4)
  exact (A.parallelPair B).routeInto (gaussianFractionDirectory hq .add)
    (fun {_shape _layer _wire} _ _ h => .copy h)

end RelativizedClasses