import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Stage
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.WorkerDepth
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.WorkerBounds
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ExpandedStages

/-! # Common workspace and clock of the full projection step -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- A common depth budget for the column circuits of a projection stage. -/
abbrev renegarProjectionClock (q : ℕ) : ℕ := 5888 * (q + 1) ^ 3

/-- The projection clock has a polynomial-time unary encoding in the word exponent. -/
theorem renegarProjectionClock_unary {q : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => renegarProjectionClock (q x)) :=
  (UnaryFn.const 5888).mul ((hq.add (.const 1)).pow_const 3)

/-- The projection clock bounds the depth of every circuit at a stage. -/
theorem renegarProjectionStageWorker_depth (S : LayerSchedule) (shape : RealQEShape)
    (limit stage i : ℕ) :
    (renegarProjectionStageWorker S shape limit stage i).depth ≤
      renegarProjectionClock (renegarSturmWordExponent limit shape) := by
  let p := renegarAugmentedParameters limit shape stage
  let q := renegarSturmWordExponent limit shape
  let base := renegarSturmRadix limit shape
  let a := quantifiedVariableCount (renegarRemainingBlocks shape (stage + 1))
  let n := renegarBlockWidthFromRight shape stage
  let t := renegarBlockScale shape
  let L := t ^ renegarAugmentedPower stage + 2
  let A := lastBlockCoefficientBank (bitSource S.width) q base a n p.tests
  have h := augmentedProjectionColumnWorker_depth_le (bitSource A.width) q n (a + 1)
    p.tests p.evenDegree base t L p.weight i
  change _ ≤ 0 + renegarProjectionClock q at h
  rw [Nat.zero_add] at h
  simpa only [renegarProjectionStageWorker, A, p, q, n, a, base, t, L] using h

/-- The directory supplies a common workspace bound over the stage's column addresses. -/
theorem renegarProjectionStage_workspace {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    (limit stage : ℕ) (within : stage ≤ limit) :
    ∃ workspace : List Bool → ℕ, DirectoryNat workspace ∧
      ∀ x i, i < 2 ^ renegarSturmWordExponent limit (qeExpandedShape limit x) →
        (renegarProjectionStageWorker (S x) (qeExpandedShape limit x) limit stage i).width
          ≤ workspace x := by
  let worker x := renegarProjectionStageWorker (S x) (qeExpandedShape limit x) limit stage
  have hW : LayerDirectory (fun x => worker (pairFst x) (Nat.fromBitsLE (pairSnd x))) :=
    renegarProjectionStageWorker_directory (hS.comp pairFst_mem_FP) limit stage within
      pairFst_mem_FP
      (DirectoryNat.read pairSnd_mem_FP)
  obtain ⟨w, hw, hw'⟩ := LayerDirectory.worker_workspace hW (qeExpandedSturmWordExponent_unary
    limit)
  exact ⟨fun x => 2 ^ w x, DirectoryNat.twoPow hw, hw'⟩

/-- The projection stage adds its clock and five framing layers to the source depth. -/
theorem renegarProjectionStage_depth (S : LayerSchedule) (shape : RealQEShape)
    (limit stage workspace clock : ℕ)
    (hClock : (renegarProjectionStageWorker S shape limit stage 0).depth ≤ clock) :
    (renegarProjectionStage S shape limit stage workspace clock).depth = S.depth + (clock + 5) := by
  let p := renegarAugmentedParameters limit shape stage
  let q := renegarSturmWordExponent limit shape
  let base := renegarSturmRadix limit shape
  let a := quantifiedVariableCount (renegarRemainingBlocks shape (stage + 1))
  let n := renegarBlockWidthFromRight shape stage
  let t := renegarBlockScale shape
  let L := t ^ renegarAugmentedPower stage + 2
  let A := lastBlockCoefficientBank (bitSource S.width) q base a n p.tests
  let K := (samplingProjectionOrdinal p.tests n p.evenDegree).size +
    (sparseProjectionOrdinal p.tests n p.evenDegree).size
  let B := augmentedBlockProjectionBank A q n (a + 1) p.tests p.evenDegree base t L p.weight
    workspace clock
  have hB : B.depth = A.depth + (clock + 2) :=
    projectionPrefixBank_depth A K (2 ^ q * 2 ^ q) workspace clock
      (renegarProjectionStageWorker S shape limit stage) hClock
  have hA : A.depth = 1 := rfl
  change (qeProjectionFrame S B (K * (2 ^ q * 2 ^ q)) (p.tests * (2 ^ q * 2 ^ q))
    (renegarImportRetained shape)).depth = _
  change S.depth + (1 + B.depth) + (1 + 0) = _
  omega

end RelativizedClasses
