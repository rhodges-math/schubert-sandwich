import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.PrefixSchedule
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.PrefixNextActive
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.Polarity
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.StageResources
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.QuantifiedResources
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.BlockCapacity

/-! # Infer resources and advance a fixed stage of the quantified prefix -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private theorem renegarProjectionStage_resultCount (A : LayerSchedule) (shape : RealQEShape)
    (limit stage workspace clock : ℕ) :
    let p := renegarAugmentedParameters limit shape stage
    let q := renegarSturmWordExponent limit shape
    let n := renegarBlockWidthFromRight shape stage
    let E := renegarAugmentedProjectionExponent limit shape
    (renegarProjectionStage A shape limit stage workspace clock).resultCount =
      (p.advanceAugmented n E).tests * (2 ^ q * 2 ^ q) + renegarImportRetained shape := by
  have route (S T : LayerSchedule) (gate : ℕ → AddressedGate) :
      (S.routeInto T gate).resultCount = T.resultCount := rfl
  simp only [renegarProjectionStage, renegarProjectionStepSchedule, qeProjectionFrame,
    RenegarBlockParameters.advanceAugmented, route]

private theorem renegarPrefixRead_idle {formula : RealQEFormula} {degree width limit stage
    q base : ℕ}
    {A previous : LayerSchedule} (inactive : (formula.shape degree width).blocks.length ≤ stage) :
    let s := formula.shape degree width
    ∀ S : BlockState (renegarRemainingBlocks s stage),
      RenegarPrefixRead formula degree width q base A previous (renegarAugmentedParameters
        limit s stage) S →
      ∃ T : BlockState (renegarRemainingBlocks s (stage + 1)),
        RenegarPrefixRead formula degree width q base A previous (renegarAugmentedParameters limit s
          (stage + 1)) T := by
  intro s S h
  change s.blocks.length ≤ stage at inactive
  have hBlocks : renegarRemainingBlocks s stage = renegarRemainingBlocks s (stage + 1) := by
    simp only [renegarRemainingBlocks, Nat.sub_eq_zero_of_le inactive,
      Nat.sub_eq_zero_of_le (inactive.trans (Nat.le_succ _))]
  have hP : renegarAugmentedParameters limit s (stage + 1) = renegarAugmentedParameters limit
    s stage := by
    simp only [renegarAugmentedParameters, not_lt_of_ge inactive, ite_false]
  refine ⟨hBlocks ▸ S, ?_⟩
  rw [hP]
  exact h.cast hBlocks

/-- Extend the verified schedule by one block, preserving the previous state on exhausted inputs. -/
theorem RenegarPrefixSchedule.next {limit stage : ℕ} (within : stage + 1 ≤ limit)
    (P : RenegarPrefixSchedule limit stage) :
    Nonempty (RenegarPrefixSchedule limit (stage + 1)) := by
  let shape := qeExpandedShape limit
  let q x := renegarSturmWordExponent limit (shape x)
  let p x := renegarAugmentedParameters limit (shape x) stage
  let next x := renegarAugmentedParameters limit (shape x) (stage + 1)
  let n x := renegarBlockWidthFromRight (shape x) stage
  let kept x := renegarImportRetained (shape x)
  let polarity x := renegarUniversalFromRight (shape x) stage
  let hd := renegarAugmentedParameters_directory limit stage
  let hdNext := renegarAugmentedParameters_directory limit (stage + 1)
  let hq := qeExpandedSturmWordExponent_unary limit
  let stageLe := Nat.le_of_succ_le within
  obtain ⟨w, hw, hWide⟩ := renegarProjectionStage_workspace P.coefficientDirectory limit
    stage stageLe
  let clock x := renegarProjectionClock (q x)
  let hClock := renegarProjectionClock_unary hq
  let A x := renegarProjectionStage (P.coefficients x) (shape x) limit stage (w x) (clock x)
  have hA : LayerDirectory A := renegarProjectionStage_directory P.coefficientDirectory hw
    (DirectoryNat.ofUnary hClock) limit stage stageLe
  have htA : UnaryFn (fun x => (A x).depth) :=
    (P.coefficientDepth.add (hClock.add (.const 5))).of_eq (fun x =>
      (renegarProjectionStage_depth (P.coefficients x) (shape x) limit stage (w x) (clock x)
        (renegarProjectionStageWorker_depth (P.coefficients x) (shape x) limit stage 0)).symm)
  obtain ⟨cw, ct, tw, tt, hT, htT, hChart, hChild⟩ := qeQuantifiedTruthStep_uniform
    P.predicateDirectory P.predicateDepth hq hd.1 hdNext.1 (qeExpandedWidthFromRight_unary
      limit stage)
    hd.evenDegree (qeExpandedRetained_directory limit) (qeExpandedUniversalFromRight_fpPred
      limit stage)
  let T x := qeQuantifiedTruthStep (P.predicate x) (q x) (p x).tests (next x).tests (n x)
    (p x).evenDegree
    (kept x) (cw x) (ct x) (tw x) (tt x) (polarity x)
  let enabled x := stage < (shape x).blocks.length
  let data x := if enabled x then A x else P.coefficients x
  let truth x := if enabled x then T x else P.predicate x
  let hEnabled := qeExpandedStageActive_fpPred limit stage
  have hDataDepth : UnaryFn (fun x => (data x).depth) :=
    (UnaryFn.ite hEnabled htA P.coefficientDepth).of_eq (fun x => by
      change (if enabled x then (A x).depth else (P.coefficients x).depth) = (data x).depth
      unfold data
      split <;> rfl)
  have hTruthDepth : UnaryFn (fun x => (truth x).depth) :=
    (UnaryFn.ite hEnabled htT P.predicateDepth).of_eq (fun x => by
      change (if enabled x then (T x).depth else (P.predicate x).depth) = (truth x).depth
      unfold truth
      split <;> rfl)
  have hHold (x : List Bool) (h : ¬ enabled x) : next x = p x := by
    unfold enabled at h
    simp only [next, p, renegarAugmentedParameters, h, ite_false]
  refine ⟨⟨data, truth, LayerDirectory.ite hEnabled hA P.coefficientDirectory,
    LayerDirectory.ite hEnabled hT P.predicateDirectory, hDataDepth, hTruthDepth, ?_, ?_,
      ?_, ?_, ?_⟩⟩
  · intro x
    by_cases h : enabled x <;> simp only [data, h, ite_true, ite_false]
    · exact P.coefficientLiterals x
    · exact P.coefficientLiterals x
  · intro x
    change (truth x).literalCount = 1 + 2 * (next x).tests + kept x
    by_cases h : enabled x
    · simp only [truth, h, ite_true]
      rfl
    · rw [hHold x h]
      simpa only [truth, h, ite_false] using P.predicateLiterals x
  · intro x
    by_cases h : enabled x
    · simp only [truth, h, ite_true, T, qeQuantifiedTruthStep_resultCount]
    · simpa only [truth, h, ite_false] using P.predicateResult x
  · intro x
    change (data x).resultCount = (next x).tests * (2 ^ q x * 2 ^ q x) + kept x
    by_cases h : enabled x
    · have h' : stage < (shape x).blocks.length := h
      simpa only [data, h, ite_true, A, next, renegarAugmentedParameters, h'] using
        renegarProjectionStage_resultCount (P.coefficients x) (shape x) limit stage (w x) (clock x)
    · rw [hHold x h]
      simpa only [data, h, ite_false] using P.coefficientResult x
  · intro formula degree width hBlock hFit s packet
    have hShape : qeExpandedShape limit packet = s := qeExpandedShape_code limit s hBlock
    obtain ⟨S, hS⟩ := P.reads formula degree width hBlock hFit
    by_cases active : stage < s.blocks.length
    · have active' : enabled packet := by
        change stage < (qeExpandedShape limit packet).blocks.length
        rw [hShape]
        exact active
      let Q := renegarAugmentedParameters limit s (stage + 1)
      have hCount := renegarProjectionStage_momentCount limit (stage + 1) within s
      have hBound : max 1 Q.tests ≤ 2 ^ renegarSturmWordExponent limit s := by
        change 6 * Q.tests + 3 ≤ 2 ^ renegarSturmWordExponent limit s at hCount
        exact max_le (Nat.one_le_of_lt (Nat.two_pow_pos _)) (by omega)
      have chartBounds := hChart packet
      have childBounds := hChild packet
      dsimp only [p, q, kept, shape, next, n] at chartBounds childBounds
      rw [hShape] at chartBounds childBounds
      obtain ⟨U, hU⟩ := P.reads_next_active stageLe formula degree width packet hShape active S hS
        (w packet) (clock packet) (cw packet) (ct packet) (tw packet) (tt packet)
        (fun i hi => by
          have hj : i < 2 ^ renegarSturmWordExponent limit (qeExpandedShape limit packet) := by
            rw [hShape]
            exact hi.trans_le hBound
          exact ⟨by simpa only [hShape] using hWide packet i hj,
            by simpa only [clock, q, shape, hShape] using
              renegarProjectionStageWorker_depth (P.coefficients packet) s limit stage i⟩)
        chartBounds childBounds
      exact ⟨U, by simpa only [data, truth, active', ite_true, A, T, p, q, kept, shape, hShape,
        next, n, polarity] using hU⟩
    · have active' : ¬ enabled packet := by
        change ¬ stage < (qeExpandedShape limit packet).blocks.length
        rw [hShape]
        exact active
      obtain ⟨U, hU⟩ := renegarPrefixRead_idle (limit := limit) (Nat.le_of_not_gt active) S hS
      exact ⟨U, by simpa only [data, truth, active', ite_false] using hU⟩

/-- Construct a verified prefix schedule for every stage within the block limit. -/
theorem renegarPrefixSchedule_exists (limit stage : ℕ) (within : stage ≤ limit) :
    Nonempty (RenegarPrefixSchedule limit stage) := by
  induction stage with
  | zero => exact renegarPrefixSchedule_initial limit
  | succ stage ih =>
    obtain ⟨P⟩ := ih (Nat.le_of_succ_le within)
    exact P.next within

end RelativizedClasses
