import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Chart.Core
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.UniformNetworkRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.UniformNetwork

/-! # A chart may choose its balanced merge height from its compact shape -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Build the recovery leaf packets and run the variable-depth merge network to obtain the chart
root table. -/
noncomputable def recoveryVariableChartRoot (S : LayerSchedule)
    (q t c m D levels slots wordStart : ℕ) : LayerSchedule :=
  let A := recoveryLeafSchedule S q D levels slots m wordStart
  let N := recoveryVariableNetwork q slots S.width t c m D wordStart levels
  A.routeInto N AddressedGate.copy

/-- The leaf-to-root chart recovery schedule has a polynomial-time directory. -/
theorem recoveryVariableChartRoot_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q t c m D levels slots wordStart : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn t) (hc : UnaryFn c) (hl : UnaryFn levels)
    (hm : DirectoryNat m) (hD : DirectoryNat D) (hSlots : DirectoryNat slots) (hWord : DirectoryNat
      wordStart) :
    LayerDirectory (fun x => recoveryVariableChartRoot (S x) (q x) (t x) (c x) (m x) (D x)
      (levels x) (slots x) (wordStart x)) :=
  (recoveryLeafSchedule_directory hS hq hD hl hSlots hm hWord).routeInto
    (recoveryVariableNetwork_directory hq ht hc hl hSlots hS.width hm hD hWord) (fun _ _ h =>
      .copy h)

/-- The complete table and the shared register suffix coincide with recursive composition. -/
theorem recoveryVariableChartRoot_prefix (S : LayerSchedule)
    (q t c m D levels slots wordStart : ℕ) (input : Fin S.literalCount → Bool) :
    let native := recoveryChartRootRegisters S q t c m D levels slots wordStart
    let system := recoveryVariableChartRoot S q t c m D levels slots wordStart
    ∀ i : Fin native.resultCount,
      system.contents input system.depth i.val = native.contents input native.depth i.val := by
  intro native system i
  let A := recoveryLeafSchedule S q D levels slots m wordStart
  let W := recoveryVariableNetwork q slots S.width t c m D wordStart levels
  let N := recoverySignNetwork q slots S.width t c m D wordStart levels levels
  let frame := fun r => recoveryMergeFrameWidth q slots S.width r
  let pair := recoveryNetworkPair q slots S.width t c m D wordStart
  let seed : Fin (2 ^ levels * frame 0 + S.width) → Bool := fun j => A.contents input A.depth j.val
  have hVar := A.routeInto_contents W AddressedGate.copy input
  have hNative := A.routeInto_contents N AddressedGate.copy input
  change system.contents input system.depth = W.contents seed W.depth at hVar
  change native.contents input native.depth = N.contents (signMergeNetworkInputs levels S.width
    frame pair levels seed) N.depth at hNative
  rw [hVar, hNative]
  exact recoveryVariableNetwork_prefix seed levels le_rfl i

/-- The complete chart reads the augmented sign row, recovers its roots and retains the source. -/
noncomputable def augmentedSparseRecoveryChart (S : LayerSchedule) (m n d q t c levels slots
    rowStart chart : ℕ) :
    LayerSchedule :=
  let F := augmentedSturmChartWordFrame S m n d q t rowStart chart
  let tests := sparseProjectionTestCount m n d
  let root := recoveryVariableChartRoot F q t c tests (sampleFactorBound n d) levels slots 0
  recoveryChartOutput root q slots tests (2 ^ levels * 2 + 1) 0

end RelativizedClasses
