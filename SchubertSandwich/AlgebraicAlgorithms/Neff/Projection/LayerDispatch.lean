import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Core

/-! # A bounded bank of masked circuits with a common result shape -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Run the fixed circuit and retain its guard through the whole calculation. -/
def neffMaskedLayerArm (sourceWidth payload : ℕ) (worker : LayerSchedule) (accept : AddressedGate) :
    LayerSchedule :=
  let source := bitSource sourceWidth
  let A := source.routeInto (worker.carryAlong 1) (worker.carryRoute .copy (fun _ => accept))
  A.routeInto (bitSource payload) (fun i => .conj i worker.width)

/-- Index a padded circuit whose payload bits are masked by its selection gate. -/
theorem neffMaskedLayerArm_directory {sourceWidth payload : List Bool → ℕ}
    {worker : List Bool → LayerSchedule} {accept : List Bool → AddressedGate}
    (hs : DirectoryNat sourceWidth) (hp : DirectoryNat payload) (hw : LayerDirectory worker)
    (ha : ∀ {shape : List Bool → List Bool}, shape ∈ FP → DirectoryGate (accept ∘ shape)) :
    LayerDirectory (fun x => neffMaskedLayerArm (sourceWidth x) (payload x) (worker x)
      (accept x)) := by
  let A := (LayerDirectory.source hs).routeCarryAlong hw (DirectoryNat.constant 1)
    (core := fun _ => AddressedGate.copy) (hold := fun x _ => accept x)
    (fun _ _ hi => .copy hi) (fun h _ _ => ha h)
  exact A.routeInto (LayerDirectory.source hp) (fun hf _ hi => .conj hi (hw.width.comp hf))

/-- Equalize all circuits' workspace and clocks before computing the union of their guarded
outputs. -/
def neffPaddedLayerArm (sourceWidth payload workspace clock : ℕ) (worker : LayerSchedule)
    (accept : AddressedGate) : LayerSchedule :=
  let W := neffMaskedLayerArm sourceWidth payload worker accept
  (W.zeroExtend (max workspace W.width) (le_max_right _ _)).holdResults (clock - W.depth)

/-- Run the padded circuits in parallel and combine their masked payloads by bitwise disjunction. -/
def neffLayerDispatch (S : LayerSchedule) (exponent payload workspace clock : ℕ)
    (worker : ℕ → LayerSchedule) (accept : ℕ → AddressedGate) : LayerSchedule :=
  let arm (i : ℕ) := neffPaddedLayerArm S.width payload workspace clock (worker i) (accept i)
  let B := sturmSharedInputBank S (2 ^ exponent) arm
  sturmWordDisjunction B exponent payload (fun bit i => i * (arm 0).width + bit)

/-- Index each padded circuit and its mask, then route their payloads into the shared bitwise
disjunction. -/
theorem neffLayerDispatch_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {e payload workspace clock : List Bool → ℕ} (he : UnaryFn e)
    (hp : DirectoryNat payload) (hw : DirectoryNat workspace) (hc : DirectoryNat clock)
    {worker : List Bool → ℕ → LayerSchedule} {accept : List Bool → ℕ → AddressedGate}
    (hWorker : ∀ {shape : List Bool → List Bool} {i : List Bool → ℕ},
      shape ∈ FP → DirectoryNat i → LayerDirectory (fun x => worker (shape x) (i x)))
    (hAccept : ∀ {shape : List Bool → List Bool} {i : List Bool → ℕ},
      shape ∈ FP → DirectoryNat i → DirectoryGate (fun x => accept (shape x) (i x))) :
    LayerDirectory (fun x => neffLayerDispatch (S x) (e x) (payload x) (workspace x) (clock x)
      (worker x) (accept x)) := by
  let arm x i := neffPaddedLayerArm (S x).width (payload x) (workspace x) (clock x) (worker x i)
    (accept x i)
  have hArm {shape : List Bool → List Bool} {i : List Bool → ℕ}
      (hs : shape ∈ FP) (hi : DirectoryNat i) : LayerDirectory (fun x => arm (shape x) (i x)) := by
    have W := neffMaskedLayerArm_directory (accept := fun x => accept (shape x) (i x))
      (hS.width.comp hs) (hp.comp hs) (hWorker hs hi)
      (fun hf => hAccept (mem_FP_comp hf hs) (hi.comp hf))
    exact (W.zeroExtend ((hw.comp hs).max W.width) (fun _ => le_max_right _ _)).holdResults
      ((hc.comp hs).sub W.depth)
  let h0 := hArm id_mem_FP (.constant 0)
  let T := sturmSharedInputBankDirectory (worker := arm) hS (DirectoryNat.twoPow he) h0 hArm
  exact sturmWordDisjunctionDirectory T he hp
    (addr := fun x bit i => i * (arm x 0).width + bit)
    (fun hx hb hi => (hi.mul (h0.width.comp hx)).add hb)

end RelativizedClasses
