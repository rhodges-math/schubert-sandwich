import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.NormalizedPair.DispatchBudget
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Joint.BudgetRoot
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.PortsDirectory

/-! # Concrete fixed-degree projection normalization behind the raw-degree dispatcher -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Padded slots use an in-cap normalization matrix and its exact coefficient scale. -/
abbrev neffNormalizedProjectionWorker (q cap bits slot : ℕ) : LayerSchedule :=
  let degree := min slot cap
  let size := neffRootMatrixSize cap
  neffProjectionNormalizeSchedule q size degree (integerMultiplicityScaleBits size degree bits)

/-- The positive coordinate numerator, denominator and both degree tags. -/
abbrev neffNormalizedProjectionSchedule (q cap bits workspace clock : ℕ) : LayerSchedule :=
  neffNormalizedCoordinateDispatch q workspace clock (neffNormalizedProjectionWorker q cap bits)

/-- The common cap matrix and each static slot's scale have compact addresses. -/
theorem neffNormalizedProjectionWorker_directory {q cap bits slot : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat cap) (hb : DirectoryNat bits) (hs : DirectoryNat slot) :
    LayerDirectory (fun x => neffNormalizedProjectionWorker (q x) (cap x) (bits x) (slot x)) := by
  let hDegree := hs.min hc
  let hSize := neffRootMatrixSize_directory hc
  let hWidth := integerMultiplicityScaleBits_directory hSize hDegree hb
    (integerMultiplicityLogDepth_unary hDegree)
  exact neffProjectionNormalizeDirectory hq hSize hDegree hWidth

/-- The clamped slot and common matrix cap also give unary arm depth. -/
theorem neffNormalizeArm_depth_unary {q cap bits slot : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat cap) (hs : DirectoryNat slot) :
    UnaryFn (fun x => (neffNormalizedProjectionWorker (q x) (cap x) (bits x) (slot x)).depth) :=
  neffProjectionNormalizeDepth_unary hq (neffRootMatrixSize_directory hc) (hs.min hc)

/-- The concrete circuit family admits one compact register budget and clock for all padded
slots. -/
theorem neffNormalizedProjectionSchedule_budget {q cap bits : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat cap) (hb : DirectoryNat bits) :
    ∃ workspace clock : List Bool → ℕ, DirectoryNat workspace ∧ UnaryFn clock ∧
      ∀ (shape : List Bool) (i : Fin (2 ^ q shape)),
        let W := neffNormalizedCoordinateArm (q shape) i.val
          (neffNormalizedProjectionWorker (q shape) (cap shape) (bits shape) i.val)
        let A := neffMaskedLayerArm (neffNormalizedRawMask (q shape)).width
          (neffNormalizedCoordinatePayload (q shape)) W (.copy i.val)
        A.width ≤ workspace shape ∧ A.depth ≤ clock shape :=
  neffNormalizedCoordinateDispatch_budget hq
    (fun hs hd => neffNormalizedProjectionWorker_directory (hq.comp hs) (hc.comp hs)
      (hb.comp hs) hd)
    (neffNormalizeArm_depth_unary (hq.comp pairFst_mem_FP)
      (hc.comp pairFst_mem_FP) (DirectoryNat.read pairSnd_mem_FP))

/-- The selected normalized coordinate record has a compact directory. -/
theorem neffProjectionNorm_directory {q cap bits workspace clock : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat cap) (hb : DirectoryNat bits)
    (hw : DirectoryNat workspace) (ht : UnaryFn clock) :
    LayerDirectory (fun x => neffNormalizedProjectionSchedule (q x) (cap x) (bits x)
      (workspace x) (clock x)) :=
  neffNormalizeDispatch_directory hq hw (DirectoryNat.ofUnary ht)
    (fun hs hd => neffNormalizedProjectionWorker_directory (hq.comp hs) (hc.comp hs)
      (hb.comp hs) hd)

/-- The exact degree-mask overhead preserves the unary clock of the chosen budget. -/
theorem neffProjectionNorm_depth_unary {q cap bits workspace clock : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn clock)
    (hClock : ∀ shape, (neffMaskedLayerArm (neffNormalizedRawMask (q shape)).width
      (neffNormalizedCoordinatePayload (q shape))
      (neffNormalizedCoordinateArm (q shape) 0 (neffNormalizedProjectionWorker (q shape) (cap shape)
        (bits shape) 0)) (.copy 0)).depth ≤ clock shape) :
    UnaryFn (fun x => (neffNormalizedProjectionSchedule (q x) (cap x) (bits x)
      (workspace x) (clock x)).depth) :=
  neffNormalizeDispatch_depth_unary hq ht
    (fun x => neffNormalizedProjectionWorker (q x) (cap x) (bits x)) hClock

/-- The raw input and the normalized output both use the prescribed contiguous widths. -/
theorem neffProjectionNorm_literals (q cap bits workspace clock : ℕ) :
    (neffNormalizedProjectionSchedule q cap bits workspace clock).literalCount = 2 ^ q * 2 ^ q
      := rfl

/-- Every normalized projection arm has the same padded coordinate record length. -/
theorem neffProjectionNorm_resultCount (q cap bits workspace clock : ℕ) :
    (neffNormalizedProjectionSchedule q cap bits workspace clock).resultCount =
      neffNormalizedCoordinatePayload q := rfl

end RelativizedClasses
