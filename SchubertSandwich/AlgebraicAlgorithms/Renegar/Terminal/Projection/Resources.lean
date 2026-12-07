import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Projection.Frame
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.WorkerDepth
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.Depth
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.WorkerBounds

/-! # Time-constructible resources for the free projection and sign frame -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- One column reads the packed derivative chart as its initial register array. -/
noncomputable abbrev qeFreeProjectionColumnWorker (S : LayerSchedule)
    (q m D d base scale size weight ordinal : ℕ) : LayerSchedule :=
  let A := qeFreeChartInputSchedule S q m D AddressedGate.copy
  augmentedProjectionColumnWorker (bitSource A.width) q 1 0 (m * (D + 1)) d base scale size
    weight ordinal

/-- Each free projection column has depth bounded by a fixed cubic in the word exponent. -/
theorem qeFreeProjectionColumnWorker_depth_le (S : LayerSchedule)
    (q m D d base scale size weight ordinal : ℕ) :
    (qeFreeProjectionColumnWorker S q m D d base scale size weight ordinal).depth ≤ 5888 *
      (q + 1) ^ 3 := by
  have h := augmentedProjectionColumnWorker_depth_le
    (bitSource (qeFreeChartInputSchedule S q m D AddressedGate.copy).width)
    q 1 0 (m * (D + 1)) d base scale size weight ordinal
  change (qeFreeProjectionColumnWorker S q m D d base scale size weight ordinal).depth ≤ 0 + _ at h
  rwa [Nat.zero_add] at h

private theorem qeFreeChartInputSchedule_depth (S : LayerSchedule) (q m D : ℕ) :
    (qeFreeChartInputSchedule S q m D AddressedGate.copy).depth =
      S.depth + (parallelDerivativeSchedule q 0).depth + 2 := by
  change S.depth + (1 + (parallelDerivativeSchedule q 0).depth) + (1 + 0) = _
  omega

private theorem qeFreeDerivativeDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (parallelDerivativeSchedule (q x) 0).depth) := by
  let source x := bitSource (2 ^ q x * 2 ^ q x)
  let route x := wordProductFactorRoute (q x) (derivativeFactorGate (q x) 0)
  have hSource : UnaryFn (fun x => (source x).depth) := UnaryFn.const 0
  exact (wordProductSumsDepth_unary hq hSource route).add ((UnaryFn.const 1).add (.const 0))

/-- The derivative bank and the synchronized projection bank contribute their depths once. -/
theorem qeFreeProjectionFrame_depth (S : LayerSchedule)
    (q m D d base scale size weight workspace clock : ℕ)
    (hClock : (qeFreeProjectionColumnWorker S q m D d base scale size weight 0).depth ≤ clock) :
    (qeFreeProjectionFrame S q m D d base scale size weight workspace clock).depth =
      S.depth + (parallelDerivativeSchedule q 0).depth + clock + 6 := by
  let tests := m * (D + 1)
  let count := qeFreeProjectionCount tests d
  let width := 2 ^ q * 2 ^ q
  let A := qeFreeChartInputSchedule S q m D AddressedGate.copy
  let B := augmentedBlockProjectionBank (bitSource A.width) q 1 0 tests d base scale size weight
    workspace clock
  have hA : A.depth = S.depth + (parallelDerivativeSchedule q 0).depth + 2 :=
    qeFreeChartInputSchedule_depth S q m D
  have hb := projectionPrefixBank_depth (bitSource A.width) count width workspace clock
    (qeFreeProjectionColumnWorker S q m D d base scale size weight) hClock
  have hB : B.depth = clock + 2 := hb.trans (Nat.zero_add _)
  change (qeProjectionFrame A B (count * width) (tests * width) S.width).depth = _
  change A.depth + (1 + B.depth) + (1 + 0) = _
  omega

/-- The sign readout adds one linear-depth pass to the free projection frame. -/
theorem qeFreeProjectedSignFrame_depth (S : LayerSchedule)
    (q m D d base scale size weight workspace clock : ℕ)
    (hClock : (qeFreeProjectionColumnWorker S q m D d base scale size weight 0).depth ≤ clock) :
    (qeFreeProjectedSignFrame S q m D d base scale size weight workspace clock).depth =
      S.depth + (parallelDerivativeSchedule q 0).depth + clock + q + 12 := by
  let F := qeFreeProjectionFrame S q m D d base scale size weight workspace clock
  let count := qeFreeProjectionCount (m * (D + 1)) d
  change (qeFreeProjectionSignBank F q count 0 (count * (2 ^ q * 2 ^ q)) S.width).depth = _
  rw [qeFreeProjectionSignBank_depth]
  have hF : F.depth = S.depth + (parallelDerivativeSchedule q 0).depth + clock + 6 :=
    qeFreeProjectionFrame_depth S q m D d base scale size weight workspace clock hClock
  omega

/-- Compute the exact unary sign-frame depth from the source and projection clocks. -/
theorem qeFreeProjectedSignFrame_depth_unary {S : List Bool → LayerSchedule}
    (hDepth : UnaryFn (fun x => (S x).depth))
    {q m D d base scale size weight workspace clock : List Bool → ℕ} (hq : UnaryFn q)
    (hClock : UnaryFn clock)
    (hBound : ∀ x, (qeFreeProjectionColumnWorker (S x) (q x) (m x) (D x) (d x) (base x)
      (scale x) (size x) (weight x) 0).depth ≤ clock x) :
    UnaryFn (fun x => (qeFreeProjectedSignFrame (S x) (q x) (m x) (D x) (d x)
      (base x) (scale x) (size x) (weight x) (workspace x) (clock x)).depth) := by
  apply ((((hDepth.add (qeFreeDerivativeDepth_unary hq)).add hClock).add hq).add (.const 12)).of_eq
  intro x
  exact (qeFreeProjectedSignFrame_depth (S x) (q x) (m x) (D x) (d x) (base x)
    (scale x) (size x) (weight x) (workspace x) (clock x) (hBound x)).symm

/-- All addressed columns fit one binary workspace and one unary clock, including the padded first
arm. -/
theorem qeFreeProjection_resources {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q m D d base scale size weight : List Bool → ℕ} (hq : UnaryFn q)
    (hm : DirectoryNat m) (hD : DirectoryNat D) (hd : DirectoryNat d) (hBase : DirectoryNat base)
    (hScale : UnaryFn scale) (hSize : UnaryFn size) (hWeight : DirectoryNat weight)
    (hMoment : ∀ x, 6 * (m x * (D x + 1)) + 3 ≤ 2 ^ q x) :
    ∃ workspace clock : List Bool → ℕ, DirectoryNat workspace ∧ UnaryFn clock ∧
      ∀ x i, i < max 1 (qeFreeProjectionCount (m x * (D x + 1)) (d x)) →
        let W := qeFreeProjectionColumnWorker (S x) (q x) (m x) (D x) (d x) (base x) (scale x)
          (size x) (weight x) i
        W.width ≤ workspace x ∧ W.depth ≤ clock x := by
  let tests := hm.mul (hD.add (.constant 1))
  let count := qeFreeProjectionCount_directory tests hd
  let A := qeFreeChartInputSchedule_directory (base := fun _ => AddressedGate.copy) hS hq hm hD
    (fun _ _ hi => .copy hi)
  let W x i := qeFreeProjectionColumnWorker (S x) (q x) (m x) (D x) (d x) (base x) (scale x)
    (size x) (weight x) i
  have hW : LayerDirectory (fun x => W (pairFst x) (Nat.fromBitsLE (pairSnd x))) :=
    augmentedColumnWorker_directory (LayerDirectory.source (A.width.comp pairFst_mem_FP))
      (hq.comp pairFst_mem_FP) (.const 1) (.const 0) (tests.comp pairFst_mem_FP) (hd.comp
        pairFst_mem_FP)
      (hBase.comp pairFst_mem_FP) (hScale.comp pairFst_mem_FP) (hSize.comp pairFst_mem_FP)
      (hWeight.comp pairFst_mem_FP) (DirectoryNat.read pairSnd_mem_FP) (hq.comp pairFst_mem_FP)
      (fun x => hMoment (pairFst x))
  obtain ⟨ws, hWs, hFits⟩ := LayerDirectory.worker_workspace (worker := W) hW count.size_unary
  let clock x := 5888 * (q x + 1) ^ 3
  have hClock : UnaryFn clock := (UnaryFn.const 5888).mul ((hq.add (.const 1)).pow_const 3)
  refine ⟨fun x => 2 ^ ws x, clock, DirectoryNat.twoPow hWs, hClock, ?_⟩
  intro x i hi
  let K := qeFreeProjectionCount (m x * (D x + 1)) (d x)
  have hK : max 1 K ≤ 2 ^ K.size :=
    max_le (Nat.one_le_of_lt (Nat.two_pow_pos _)) (Nat.lt_size_self _).le
  exact ⟨hFits x i (hi.trans_le hK),
    qeFreeProjectionColumnWorker_depth_le (S x) (q x) (m x) (D x) (d x) (base x)
      (scale x) (size x) (weight x) i⟩

/-- Instantiate the final free sign frame with a compact directory and an exact unary depth. -/
theorem qeFreeProjectedSignFrame_uniform {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    (hDepth : UnaryFn (fun x => (S x).depth))
    {q m D d base scale size weight : List Bool → ℕ} (hq : UnaryFn q)
    (hm : DirectoryNat m) (hD : DirectoryNat D) (hd : DirectoryNat d) (hBase : DirectoryNat base)
    (hScale : UnaryFn scale) (hSize : UnaryFn size) (hWeight : DirectoryNat weight)
    (hMoment : ∀ x, 6 * (m x * (D x + 1)) + 3 ≤ 2 ^ q x) :
    ∃ workspace clock : List Bool → ℕ,
      let frame x := qeFreeProjectedSignFrame (S x) (q x) (m x) (D x) (d x)
        (base x) (scale x) (size x) (weight x) (workspace x) (clock x)
      DirectoryNat workspace ∧ UnaryFn clock ∧ LayerDirectory frame ∧ UnaryFn (fun x =>
        (frame x).depth) ∧
      ∀ x i, i < max 1 (qeFreeProjectionCount (m x * (D x + 1)) (d x)) →
        let W := qeFreeProjectionColumnWorker (S x) (q x) (m x) (D x) (d x) (base x) (scale x)
          (size x) (weight x) i
        W.width ≤ workspace x ∧ W.depth ≤ clock x := by
  obtain ⟨workspace, clock, hWorkspace, hClock, hFits⟩ :=
    qeFreeProjection_resources hS hq hm hD hd hBase hScale hSize hWeight hMoment
  refine ⟨workspace, clock, hWorkspace, hClock, qeFreeProjectedSignFrame_directory hS hq hm
    hD hd hBase
    hScale hSize hWeight hWorkspace (DirectoryNat.ofUnary hClock) hMoment, ?_, hFits⟩
  exact qeFreeProjectedSignFrame_depth_unary hDepth hq hClock fun x =>
    (hFits x 0 (lt_max_of_lt_left (by decide : 0 < 1))).2

end RelativizedClasses
