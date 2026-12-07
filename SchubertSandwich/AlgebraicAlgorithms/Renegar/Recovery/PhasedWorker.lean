import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Phase
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory

/-! # A uniform sequence of circuits with exact compact phase addresses -/

namespace RelativizedClasses

open Complexity

/-- Read the layer count of the circuit for a given recovery phase. -/
abbrev recoveryWorkerDepth (workers : ℕ → LayerSchedule) (r : ℕ) : ℕ := (workers r).depth

/-- Select the phase from the global layer, route its input at the first step and otherwise execute
its addressed gate. -/
def recoveryWorkerGate (workers : ℕ → LayerSchedule) (count layer wire : ℕ) : AddressedGate :=
  let depth := recoveryWorkerDepth workers
  let r := recoveryPhaseIndex depth count layer
  let worker := workers r
  let offset := layer - recoveryPhaseStart depth r
  if offset = 0 then
    if wire < worker.literalCount then .copy wire else .constant false
  else if wire < worker.width then ((worker.gate (offset - 1) wire).restrict worker.width).atOffset
    0
  else .constant false

/-- Each local circuit has a precise result prefix, independent of the padded register width. -/
def recoveryWorkerSchedule (workers : ℕ → LayerSchedule) (count literals results width : ℕ)
    (hLit : literals ≤ width) (hRes : results ≤ width) : LayerSchedule where
  literalCount := literals
  resultCount := results
  width := width
  depth := recoveryPhaseStart (recoveryWorkerDepth workers) count
  literalCount_le := hLit
  resultCount_le := hRes
  gate := recoveryWorkerGate workers count

/-- A stage directory is callable at any compact shape and unary stage index. -/
def RecoveryIndexedSchedule (workers : List Bool → ℕ → LayerSchedule) : Prop :=
  ∀ {shape : List Bool → List Bool} {index : List Bool → ℕ}, shape ∈ FP → UnaryFn index →
    LayerDirectory (fun x => workers (shape x) (index x))

/-- The schedule combining circuits of differing depths has a polynomial-time directory given
compact circuit fields and bounded clocks. -/
theorem recoveryWorkerSchedule_directory {workers : List Bool → ℕ → LayerSchedule}
    (hWorkers : RecoveryIndexedSchedule workers) {count literals results width cap : List Bool → ℕ}
    (hCount : UnaryFn count) (hLit : DirectoryNat literals) (hRes : DirectoryNat results)
    (hWidth : DirectoryNat width) (hCap : UnaryFn cap)
    (hL : ∀ x, literals x ≤ width x) (hR : ∀ x, results x ≤ width x)
    (hDepth : ∀ x r, r < count x → (workers x r).depth + 1 < 2 ^ cap x) :
    LayerDirectory (fun x => recoveryWorkerSchedule (workers x) (count x) (literals x)
      (results x) (width x)
      (hL x) (hR x)) := by
  let dep := fun x k => (workers x k).depth
  have hDep : RecoveryIndexedField dep := fun hS hI => (hWorkers hS hI).depth
  refine ⟨hLit, hRes, recoveryPhaseStart_directory hDep hCount hCap hDepth, hWidth, ?_⟩
  intro shape layer wire hShape hl hw
  have hReq : RecoveryIndexedField (fun x i => dep (shape x) i) := by
    intro next index hn hi
    exact hDep (mem_FP_comp hn hShape) hi
  let r := recoveryPhaseIndex_unary hReq (hCount.comp hShape) (hCap.comp hShape) hl
    (fun x i hi => hDepth (shape x) i hi)
  have hStart := recoveryPhaseStart_directory hReq r (hCap.comp hShape) (fun x i hi =>
    hDepth (shape x) i (hi.trans_le (recoveryPhaseIndex_bound _ _ _)))
  let offset := hl.sub hStart
  let W := hWorkers hShape r
  let c := DirectoryNat.constant
  exact .branch (offset.eq (c 0))
    (.branch (hw.lt W.literalCount) (.copy hw) (.constant false))
    (.branch (hw.lt W.width)
      ((W.router (shape := id) id_mem_FP (offset.sub (c 1)) hw).inBlock W.width (c 0))
        (.constant false))

end RelativizedClasses
