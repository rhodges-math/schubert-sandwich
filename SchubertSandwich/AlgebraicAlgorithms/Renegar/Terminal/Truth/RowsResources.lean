import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Truth.Rows
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.WorkerBounds
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ExpandedStages

/-! # The final truth circuits have one compact workspace and clock -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Choose a common workspace and unary clock for the free rows and certify their directory. -/
theorem qeFreeTruthRows_uniform {source previous : List Bool → LayerSchedule}
    (hS : LayerDirectory source) (hPrev : LayerDirectory previous)
    (hTime : UnaryFn (fun x => (source x).depth))
    (hPrevTime : UnaryFn (fun x => (previous x).depth))
    {m D d metadata kept : List Bool → ℕ} (hm : DirectoryNat m) (hD : DirectoryNat D)
    (hd : DirectoryNat d) (hMeta : DirectoryNat metadata) (hKept : DirectoryNat kept) :
    ∃ workspace clock : List Bool → ℕ,
      let T x := qeFreeTruthRows (source x) (previous x) (m x) (D x) (d x) (metadata x) (kept x)
        (workspace x) (clock x)
      LayerDirectory T ∧ UnaryFn (fun x => (T x).depth) ∧
      ∀ x i, i < max 1 (samplingTruthFoldRowCount (m x * (D x + 1)) 1 (d x) (recoveryChartSlots 1
        (d x))) →
        let A := qeFreeTruthChild (bitSource (source x).width) (previous x) (m x) (D x) (d x)
          (metadata x) i (kept x)
        A.width ≤ workspace x ∧ A.depth ≤ clock x := by
  let tests := hm.mul (hD.add (.constant 1))
  let charts := DirectoryNat.samplingShapeOrdinal_size tests (.const 1) hd
  let slots := (DirectoryNat.constant 3).max (DirectoryNat.sampleFactorBound_field (.const 1) hd)
  let count x := samplingTruthFoldRowCount (m x * (D x + 1)) 1 (d x) (recoveryChartSlots 1 (d x))
  have hCount : DirectoryNat count := charts.mul slots
  let W x i := qeFreeTruthChild (bitSource (source x).width) (previous x) (m x) (D x) (d x)
    (metadata x) i (kept x)
  have hWorker {shape : List Bool → List Bool} {row : List Bool → ℕ}
      (h : shape ∈ FP) (hRow : DirectoryNat row) :
      LayerDirectory (fun x => W (shape x) (row x)) :=
    qeFreeTruthChild_directory (LayerDirectory.source (hS.width.comp h)) (hPrev.comp h) (hm.comp h)
      (hD.comp h) (hd.comp h) (hMeta.comp h) hRow (hKept.comp h)
  obtain ⟨w, hw, hw'⟩ := LayerDirectory.worker_workspace (worker := W)
    (hWorker pairFst_mem_FP (DirectoryNat.read pairSnd_mem_FP)) hCount.size_unary
  let space x := 2 ^ w x
  let time x := 2 + (previous x).depth
  let hClock := (UnaryFn.const 2).add hPrevTime
  have hFit (x : List Bool) (i : ℕ) (hi : i < max 1 (count x)) :
      (W x i).width ≤ space x ∧ (W x i).depth ≤ time x := by
    have hSmall : max 1 (count x) ≤ 2 ^ (count x).size :=
      max_le Nat.one_le_two_pow (Nat.lt_size_self _).le
    refine ⟨hw' x i (hi.trans_le hSmall), ?_⟩
    change 0 + (1 + 0) + (1 + (previous x).depth) ≤ 2 + (previous x).depth
    omega
  refine ⟨space, time,
    qeTruthRowFrame_directory hS hCount (DirectoryNat.twoPow hw) (DirectoryNat.ofUnary
      hClock) hWorker,
    ?_, hFit⟩
  apply (hTime.add (hClock.add (.const 4))).of_eq
  intro x
  exact (qeTruthRowFrame_depth (source x) (count x) (space x) (time x) (W x)
    (hFit x 0 (lt_max_of_lt_left Nat.zero_lt_one)).2).symm

end RelativizedClasses
