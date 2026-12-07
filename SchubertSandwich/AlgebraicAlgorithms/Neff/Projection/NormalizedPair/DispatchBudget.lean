import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.NormalizedPair.Dispatch
import SchubertSandwich.Encodings.UnaryBounds

/-! # Choose one compact workspace and unary clock for every raw-degree slot -/

namespace RelativizedClasses

open Complexity

private theorem unaryFixedPower {f : List Bool → ℕ} (hf : UnaryFn f) (power : ℕ) :
    UnaryFn (fun x => (f x) ^ power) := by
  induction power with
  | zero => exact UnaryFn.const 1
  | succ k ih => exact (ih.mul hf).of_eq (fun _ => (pow_succ _ _).symm)

/-- Every static arm has the normalizer's depth plus the loader and two degree tags. -/
theorem neffNormalizedCoordinateArm_depth_unary {q : List Bool → ℕ} (hq : UnaryFn q)
    (d : List Bool → ℕ) {worker : List Bool → LayerSchedule} (hw : UnaryFn (fun x =>
      (worker x).depth)) :
    UnaryFn (fun x => (neffNormalizedCoordinateArm (q x) (d x) (worker x)).depth) := by
  have load : UnaryFn (fun x => (neffNormalizedCoordinateLoad (q x) (worker x)).depth) :=
    (UnaryFn.const 0).add ((UnaryFn.const 1).add hw)
  exact neffNormalizedCoordinateTags_depth_unary load hq d

/-- Compact arm directories and unary clocks give a common budget for the whole degree dispatch. -/
theorem neffNormalizedCoordinateDispatch_budget {q : List Bool → ℕ}
    (hq : UnaryFn q) {worker : List Bool → ℕ → LayerSchedule}
    (hWorker : ∀ {shape : List Bool → List Bool} {d : List Bool → ℕ},
      shape ∈ FP → DirectoryNat d → LayerDirectory (fun x => worker (shape x) (d x)))
    (hWorkerDepth : UnaryFn (fun z => (worker (pairFst z) (Nat.fromBitsLE (pairSnd z))).depth)) :
    ∃ workspace clock : List Bool → ℕ, DirectoryNat workspace ∧ UnaryFn clock ∧
      ∀ (shape : List Bool) (i : Fin (2 ^ q shape)),
        let W := neffNormalizedCoordinateArm (q shape) i.val (worker shape i.val)
        let A := neffMaskedLayerArm (neffNormalizedRawMask (q shape)).width
          (neffNormalizedCoordinatePayload (q shape)) W (.copy i.val)
        A.width ≤ workspace shape ∧ A.depth ≤ clock shape := by
  let degree := fun z => Nat.fromBitsLE (pairSnd z)
  let Q := fun z => q (pairFst z)
  let arm := fun z => neffNormalizedCoordinateArm (Q z) (degree z) (worker (pairFst z) (degree z))
  let frame := fun z => neffMaskedLayerArm (neffNormalizedRawMask (Q z)).width
    (neffNormalizedCoordinatePayload (Q z)) (arm z) (.copy (degree z))
  let hDegree := DirectoryNat.read pairSnd_mem_FP
  let hQ := hq.comp pairFst_mem_FP
  let n := DirectoryNat.twoPow hQ
  let payload := (n.mul n).add ((DirectoryNat.constant 3).mul n)
  have hArm : LayerDirectory arm :=
    neffNormalizedCoordinateArm_directory hQ hDegree (hWorker pairFst_mem_FP hDegree)
  have hFrame : LayerDirectory frame := neffMaskedLayerArm_directory
    (neffNormalizedRawMask_directory hQ).width payload hArm (fun hs => .copy (hDegree.comp hs))
  have hDepth : UnaryFn (fun z => (frame z).depth) := by
    let hA := neffNormalizedCoordinateArm_depth_unary hQ degree hWorkerDepth
    exact ((UnaryFn.const 0).add ((UnaryFn.const 1).add hA)).add
      ((UnaryFn.const 1).add (.const 0))
  obtain ⟨cw, pw, hW⟩ := Encodings.unaryFn_power_bound hFrame.width.size_unary
  obtain ⟨ct, pt, hT⟩ := Encodings.unaryFn_power_bound hDepth
  let limit := fun shape : List Bool => 2 * shape.length + q shape + 3
  have hLimit : UnaryFn limit :=
    (((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP)).add hq).add (.const 3)
  let workspace := fun x => 2 ^ (cw * (limit x) ^ pw)
  let clock := fun x => ct * (limit x) ^ pt
  refine ⟨workspace, clock,
    .twoPow ((UnaryFn.const cw).mul (unaryFixedPower hLimit pw)),
    (UnaryFn.const ct).mul (unaryFixedPower hLimit pt), ?_⟩
  intro shape i W A
  let z := pair shape i.val.bits
  have hBits : i.val.bits.length ≤ q shape := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr i.isLt
  have hSize : z.length + 1 ≤ limit shape := by
    simp only [z, pair_length, limit]
    omega
  have hz : frame z = A := by
    simp only [frame, Q, degree, arm, z, pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits, A, W]
  have hSmall := hW z
  have hTime := hT z
  rw [hz] at hSmall hTime
  refine ⟨(Nat.size_le.mp (hSmall.trans ?_)).le, hTime.trans ?_⟩
  · exact Nat.mul_le_mul_left cw (Nat.pow_le_pow_left hSize pw)
  · exact Nat.mul_le_mul_left ct (Nat.pow_le_pow_left hSize pt)

private theorem normalizedRawMask_depth (q : ℕ) : (neffNormalizedRawMask q).depth = 2 * q + 7 := by
  change 0 + (1 + (q + (1 + (0 + (1 + ((0 + (1 + q)) + 2)))) + (1 + 0))) = _
  omega

/-- The dispatcher adds its degree check and balanced output disjunction to the chosen clock. -/
theorem neffNormalizedCoordinateDispatch_depth (q workspace clock : ℕ) (worker : ℕ → LayerSchedule)
    (hClock : (neffMaskedLayerArm (neffNormalizedRawMask q).width (neffNormalizedCoordinatePayload
      q)
      (neffNormalizedCoordinateArm q 0 (worker 0)) (.copy 0)).depth ≤ clock) :
    (neffNormalizedCoordinateDispatch q workspace clock worker).depth = clock + 3 * q + 10 := by
  let F := neffNormalizedRawMask q
  let V := neffMaskedLayerArm F.width (neffNormalizedCoordinatePayload q)
    (neffNormalizedCoordinateArm q 0 (worker 0)) (.copy 0)
  change F.depth + (1 + (V.depth + (clock - V.depth))) + (1 + q) + (1 + 0) = _
  rw [Nat.add_sub_of_le (show V.depth ≤ clock from hClock), normalizedRawMask_depth]
  omega

/-- The common clock gives unary depth after the degree dispatch. -/
theorem neffNormalizeDispatch_depth_unary {q workspace clock : List Bool → ℕ}
    (hq : UnaryFn q) (hc : UnaryFn clock) (worker : List Bool → ℕ → LayerSchedule)
    (hClock : ∀ x, (neffMaskedLayerArm (neffNormalizedRawMask (q x)).width
      (neffNormalizedCoordinatePayload (q x)) (neffNormalizedCoordinateArm (q x) 0 (worker x 0))
      (.copy 0)).depth ≤ clock x) :
    UnaryFn (fun x => (neffNormalizedCoordinateDispatch (q x) (workspace x) (clock x)
      (worker x)).depth) :=
  ((hc.add ((UnaryFn.const 3).mul hq)).add (.const 10)).of_eq (fun x =>
    (neffNormalizedCoordinateDispatch_depth (q x) (workspace x) (clock x) (worker x)
      (hClock x)).symm)

end RelativizedClasses
