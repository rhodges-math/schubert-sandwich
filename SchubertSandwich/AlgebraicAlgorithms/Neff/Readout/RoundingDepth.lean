import SchubertSandwich.AlgebraicAlgorithms.Neff.Readout.Construction.Rounding
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.UnaryDepth

/-! # The rounding bank has cubic depth in the word address length -/

namespace RelativizedClasses

open Complexity

/-- Parallel coordinate rounding adds the same depth for each root. -/
theorem neffRoundingBank_depth (source : LayerSchedule)
    (q width precision count bits base stride : ℕ) :
    (neffRoundingBank source q width precision count bits base stride).depth =
      source.depth + (78 + q * (41 + q * (15 + 2 * q))) := by
  change source.depth + (1 + (((0 + (1 + (parallelDivisionSchedule q width).depth)) +
    (1 + ((0 + (1 + (wordSubtractSchedule q).depth)) + (1 + 3)))) + (1 + 0))) = _
  rw [parallelDivisionSchedule_depth, PolynomialSystems.Berkowitz.wordSubtractSchedule_depth]
  ring

/-- The address directory and the unary depth certificate use the same word exponent. -/
theorem neffRoundingBank_depth_unary {source : List Bool → LayerSchedule}
    {q width precision count bits base stride : List Bool → ℕ}
    (hs : UnaryFn (fun x => (source x).depth)) (hq : UnaryFn q) :
    UnaryFn (fun x => (neffRoundingBank (source x) (q x) (width x) (precision x)
      (count x) (bits x) (base x) (stride x)).depth) := by
  let inner := (UnaryFn.const 15).add (UnaryFn.const 2 |>.mul hq)
  let outer := (UnaryFn.const 41).add (hq.mul inner)
  exact (hs.add ((UnaryFn.const 78).add (hq.mul outer))).of_eq fun x =>
    (neffRoundingBank_depth (source x) (q x) (width x) (precision x)
      (count x) (bits x) (base x) (stride x)).symm

end RelativizedClasses
