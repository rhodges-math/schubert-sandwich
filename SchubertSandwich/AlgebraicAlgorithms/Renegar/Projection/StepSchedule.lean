import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.BlockBank
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.LastBlockCoefficientBank
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.ProjectionFrame
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.AugmentedRecurrence

/-! # Project one quantified block without losing the Boolean input -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

/-- Return the coefficients of the next augmented state, followed by the original metadata. -/
noncomputable def renegarProjectionStepSchedule (S : LayerSchedule)
    (q base earlier fiber m d scale size weight workspace clock saved : ℕ) : LayerSchedule :=
  let input := lastBlockCoefficientBank (bitSource S.width) q base earlier fiber m
  let worker := augmentedBlockProjectionBank input q fiber (earlier + 1) m d base scale size
    weight workspace clock
  let count := (samplingProjectionOrdinal m fiber d).size + (sparseProjectionOrdinal m fiber d).size
  qeProjectionFrame S worker (count * Wd q) (m * Wd q) saved

/-- A directory for the source state and the numeric projection parameters gives a directory for the
projection step. -/
theorem renegarProjectionStepSchedule_directory {S : List Bool → LayerSchedule}
    (hS : LayerDirectory S)
    {q base earlier fiber m d scale size weight workspace clock saved momentBits : List Bool → ℕ}
    (hq : UnaryFn q) (hBase : DirectoryNat base) (ha : UnaryFn earlier)
    (hn : UnaryFn fiber) (hm : DirectoryNat m) (hd : DirectoryNat d)
    (ht : UnaryFn scale) (hL : UnaryFn size) (hW : DirectoryNat weight)
    (hWork : DirectoryNat workspace) (hClock : DirectoryNat clock) (hSaved : DirectoryNat saved)
    (hMomentBits : UnaryFn momentBits) (hMoment : ∀ x, 6 * m x + 3 ≤ 2 ^ momentBits x) :
    LayerDirectory (fun x => renegarProjectionStepSchedule (S x) (q x) (base x) (earlier x)
      (fiber x)
      (m x) (d x) (scale x) (size x) (weight x) (workspace x) (clock x) (saved x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let count := (DirectoryNat.samplingProjectionOrdinal_size hm hn hd).add
    (DirectoryNat.sparseProjectionOrdinal_size hm hn hd)
  let input := lastBlockCoefficientBank_directory (LayerDirectory.source hS.width) hq hBase ha hn hm
  let worker := augmentedBlockProjectionBank_directory input hq hn (ha.add (.const 1)) hm hd hBase
    ht hL hW hWork hClock hMomentBits hMoment
  exact qeProjectionFrame_directory hS worker (count.mul W) (hm.mul W) hSaved

end RelativizedClasses
