import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.Input
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.BlockBank
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.ProjectionFrame
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Projection.SignsLayout

/-! # Project the free derivative chart while retaining the original free-state coefficients -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

/-- Count the sampling projection columns and the sparse projection columns of the free chart. -/
abbrev qeFreeProjectionCount (tests d : ℕ) : ℕ :=
  (samplingProjectionOrdinal tests 1 d).size + (sparseProjectionOrdinal tests 1 d).size

/-- Compute the free projection column count from the two ordinal sizes. -/
theorem qeFreeProjectionCount_directory {tests d : List Bool → ℕ}
    (ht : DirectoryNat tests) (hd : DirectoryNat d) :
    DirectoryNat (fun x => qeFreeProjectionCount (tests x) (d x)) :=
  (DirectoryNat.samplingProjectionOrdinal_size ht (.const 1) hd).add
    (DirectoryNat.sparseProjectionOrdinal_size ht (.const 1) hd)

/-- Compute the constant columns of the one-variable derivative chart. -/
noncomputable def qeFreeProjectionFrame (S : LayerSchedule)
    (q m D d base scale size weight workspace clock : ℕ) : LayerSchedule :=
  let tests := m * (D + 1)
  let A := qeFreeChartInputSchedule S q m D AddressedGate.copy
  let B := augmentedBlockProjectionBank (bitSource A.width) q 1 0 tests d base scale size weight
    workspace clock
  qeProjectionFrame A B (qeFreeProjectionCount tests d * Wd q) (tests * Wd q) S.width

/-- Address the free derivative inputs, parallel projection columns and retained source. -/
theorem qeFreeProjectionFrame_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q m D d base scale size weight workspace clock : List Bool → ℕ} (hq : UnaryFn q)
    (hm : DirectoryNat m) (hD : DirectoryNat D) (hd : DirectoryNat d) (hBase : DirectoryNat base)
    (hScale : UnaryFn scale) (hSize : UnaryFn size) (hWeight : DirectoryNat weight)
    (hWork : DirectoryNat workspace) (hClock : DirectoryNat clock)
    (hMoment : ∀ x, 6 * (m x * (D x + 1)) + 3 ≤ 2 ^ q x) :
    LayerDirectory (fun x => qeFreeProjectionFrame (S x) (q x) (m x) (D x) (d x) (base x)
      (scale x) (size x) (weight x) (workspace x) (clock x)) := by
  let W := (DirectoryNat.twoPow hq).mul (DirectoryNat.twoPow hq)
  let tests := hm.mul (hD.add (.constant 1))
  let count := qeFreeProjectionCount_directory tests hd
  let A := qeFreeChartInputSchedule_directory (base := fun _ => AddressedGate.copy) hS hq hm hD
    (fun _ _ hi => .copy hi)
  let B := augmentedBlockProjectionBank_directory (LayerDirectory.source A.width) hq (.const 1)
    (.const 0)
    tests hd hBase hScale hSize hWeight hWork hClock hq hMoment
  exact qeProjectionFrame_directory A B (count.mul W) (tests.mul W) hS.width

/-- The final chart's projected signs are followed by the full free-state frame. -/
noncomputable def qeFreeProjectedSignFrame (S : LayerSchedule)
    (q m D d base scale size weight workspace clock : ℕ) : LayerSchedule :=
  let count := qeFreeProjectionCount (m * (D + 1)) d
  let F := qeFreeProjectionFrame S q m D d base scale size weight workspace clock
  qeFreeProjectionSignBank F q count 0 (count * Wd q) S.width

/-- Compute the directory of the free projection bank followed by its sign extraction. -/
theorem qeFreeProjectedSignFrame_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q m D d base scale size weight workspace clock : List Bool → ℕ} (hq : UnaryFn q)
    (hm : DirectoryNat m) (hD : DirectoryNat D) (hd : DirectoryNat d) (hBase : DirectoryNat base)
    (hScale : UnaryFn scale) (hSize : UnaryFn size) (hWeight : DirectoryNat weight)
    (hWork : DirectoryNat workspace) (hClock : DirectoryNat clock)
    (hMoment : ∀ x, 6 * (m x * (D x + 1)) + 3 ≤ 2 ^ q x) :
    LayerDirectory (fun x => qeFreeProjectedSignFrame (S x) (q x) (m x) (D x) (d x) (base x)
      (scale x) (size x) (weight x) (workspace x) (clock x)) := by
  let W := (DirectoryNat.twoPow hq).mul (DirectoryNat.twoPow hq)
  let count := qeFreeProjectionCount_directory (hm.mul (hD.add (.constant 1))) hd
  let F := qeFreeProjectionFrame_directory hS hq hm hD hd hBase hScale hSize hWeight hWork
    hClock hMoment
  exact qeFreeProjectionSignBank_directory F hq count (.constant 0) (count.mul W) hS.width

end RelativizedClasses
