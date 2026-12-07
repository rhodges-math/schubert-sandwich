import SchubertSandwich.AlgebraicAlgorithms.Neff.RealRoots.Statement
import SchubertSandwich.AlgebraicAlgorithms.Neff.RealRoots.Fill
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Bounded
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.NormalizedPair.WorkerRead
import SchubertSandwich.AlgebraicAlgorithms.Neff.Readout.Construction.Input
import SchubertSandwich.AlgebraicAlgorithms.Neff.Readout.RoundingDepth
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.CoefficientImportSize

/-! # The uniform circuit for the real roots

The circuit for an input shape reads the dense coefficients, normalizes the polynomial for Neff's
real split, runs the split selected by the two degree words, fills the unused slots, and rounds
every slot to a signed dyadic pair with denominator `2 ^ (precision + 2)`.
-/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The common word exponent of the split arms for the shape, at one more bit of precision than
requested. -/
def neffRealSplitBound (constant power : ℕ) (x : List Bool) : ℕ :=
  neffProjectionUniformSplitBound constant power (neffShapeDegree x) (neffShapeCoefficientBits x)
    (neffShapePrecision x + 1)

/-- The width of the final rounding. The split records fit words of `2 ^ neffRealSplitBound`
bits. -/
def neffRealRoundingWidth (constant power : ℕ) (x : List Bool) : ℕ :=
  2 ^ neffRealSplitBound constant power x + neffShapePrecision x + 2

/-- A number exceeding every quantity that must fit one word. -/
def neffRealCapacity (constant power : ℕ) (x : List Bool) : ℕ :=
  let w := neffRealRoundingWidth constant power x
  let d := neffShapeDegree x
  let c := neffShapeCoefficientBits x
  fixedScaleDivisionCapacity (w + 1) w + integerMultiplicityCapacity (neffRootMatrixSize d) d c +
    c + neffShapePrecision x + d + 5

/-- The word exponent of the whole circuit. -/
def neffRealWordExponent (constant power : ℕ) (x : List Bool) : ℕ :=
  max (neffRealSplitBound constant power x) (neffRealCapacity constant power x).size

/-- Dense coefficients followed by the normalization of the polynomial. -/
abbrev neffRealNormalizedFrame (q d c workspace clock : ℕ) : LayerSchedule :=
  (neffDensePrefixSchedule q d c).routeInto (neffNormalizedProjectionSchedule q d c workspace clock)
    AddressedGate.copy

/-- The split selected by the two degree words of the normalized frame. -/
abbrev neffRealDispatchFrame (wordExponent : List Bool → ℕ) (family : List Bool → LayerSchedule)
    (constant power q d c precision workspace clock : ℕ) : LayerSchedule :=
  let A := neffRealNormalizedFrame q d c workspace clock
  A.routeInto (neffProjectionBoundedDispatch (bitSource A.width) wordExponent family constant power
    q d c (precision + 1) A.width.size (neffNormalizedCoordinatePorts q)) AddressedGate.copy

/-- The complete circuit with explicit parameters. -/
abbrev neffRealRootSchedule (wordExponent : List Bool → ℕ) (family : List Bool → LayerSchedule)
    (constant power q d c precision width workspace clock : ℕ) : LayerSchedule :=
  neffRoundingBank (neffRealFill (neffRealDispatchFrame wordExponent family constant power q d c
    precision workspace clock) q d) q width precision d (c + precision + 5) (2 ^ q + 1)
    (neffRealSplitRecordWidth q)

/-- The circuit for an input shape. -/
abbrev neffRealRootStages (wordExponent : List Bool → ℕ) (family : List Bool → LayerSchedule)
    (constant power : ℕ) (workspace clock : List Bool → ℕ) (x : List Bool) : LayerSchedule :=
  neffRealRootSchedule wordExponent family constant power (neffRealWordExponent constant power x)
    (neffShapeDegree x) (neffShapeCoefficientBits x) (neffShapePrecision x)
    (neffRealRoundingWidth constant power x) (workspace x) (clock x)

/-- The split bound is computed in unary from the shape. -/
theorem neffRealSplitBound_unary (constant power : ℕ) :
    UnaryFn (neffRealSplitBound constant power) :=
  neffProjectionUniformSplitBound_unary constant power neffShapeDegree_directory
    neffShapeCoefficientBits_directory (neffShapePrecision_directory.add (.constant 1))

/-- The rounding width has a compact directory. -/
theorem neffRealRoundingWidth_directory (constant power : ℕ) :
    DirectoryNat (neffRealRoundingWidth constant power) :=
  ((DirectoryNat.twoPow (neffRealSplitBound_unary constant power)).add
    neffShapePrecision_directory).add (.constant 2)

/-- The capacity has a compact directory. -/
theorem neffRealCapacity_directory (constant power : ℕ) :
    DirectoryNat (neffRealCapacity constant power) := by
  let w := neffRealRoundingWidth_directory constant power
  let one := DirectoryNat.constant 1
  let hd := neffShapeDegree_directory
  let hc := neffShapeCoefficientBits_directory
  let division := ((w.add (w.add one)).add ((w.add one).mul (w.add one))).add (.constant 3)
  let multiplicity := integerMultiplicityCapacity_directory (neffRootMatrixSize_directory hd) hd hc
    (integerMultiplicityLogDepth_unary hd)
  exact ((((division.add multiplicity).add hc).add neffShapePrecision_directory).add hd).add
    (.constant 5)

/-- The word exponent is computed in unary from the shape. -/
theorem neffRealWordExponent_unary (constant power : ℕ) :
    UnaryFn (neffRealWordExponent constant power) :=
  (neffRealSplitBound_unary constant power).max (neffRealCapacity_directory constant power).size_unary

/-- Every quantity that must fit in one word does. -/
theorem neffRealWordExponent_spec (constant power : ℕ) (x : List Bool) :
    let q := neffRealWordExponent constant power x
    let w := neffRealRoundingWidth constant power x
    let d := neffShapeDegree x
    let c := neffShapeCoefficientBits x
    neffRealSplitBound constant power x ≤ q ∧
      fixedScaleDivisionCapacity (w + 1) w < 2 ^ q ∧
      integerMultiplicityCapacity (neffRootMatrixSize d) d c < 2 ^ q ∧
      c + neffShapePrecision x + 5 ≤ 2 ^ q ∧ c ≤ 2 ^ q ∧ d < 2 ^ q := by
  intro q w d c
  have hBig : neffRealCapacity constant power x < 2 ^ q :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  change fixedScaleDivisionCapacity (w + 1) w + integerMultiplicityCapacity (neffRootMatrixSize d)
    d c + c + neffShapePrecision x + d + 5 < 2 ^ q at hBig
  refine ⟨le_max_left _ _, by omega, by omega, by omega, by omega, by omega⟩

private theorem routeInto_depth (s t : LayerSchedule) (r : ℕ → AddressedGate) :
    (s.routeInto t r).depth = s.depth + (1 + t.depth) := rfl

/-- The dense coefficient import has depth linear in the word exponent. -/
theorem neffRealDense_depth (q d c : ℕ) :
    (neffDensePrefixSchedule q d c).depth = 2 * q + 18 := by
  change 0 + (1 + (signedInputSchedule q).depth) + (1 + 0) = _
  rw [signedInputSchedule_depth]
  omega

/-- The composed circuit has a compact directory. -/
theorem neffRealRootStages_directory {wordExponent : List Bool → ℕ} (hE : UnaryFn wordExponent)
    {family : List Bool → LayerSchedule} (hF : LayerDirectory family) (constant power : ℕ)
    {workspace clock : List Bool → ℕ} (hW : DirectoryNat workspace) (hT : UnaryFn clock) :
    LayerDirectory (neffRealRootStages wordExponent family constant power workspace clock) := by
  have hq := neffRealWordExponent_unary constant power
  have hd := neffShapeDegree_directory
  have hc := neffShapeCoefficientBits_directory
  have hp := neffShapePrecision_directory
  have hA : LayerDirectory (fun x => neffRealNormalizedFrame (neffRealWordExponent constant power x)
      (neffShapeDegree x) (neffShapeCoefficientBits x) (workspace x) (clock x)) :=
    (neffDensePrefixSchedule_directory hq hd hc).routeInto
      (neffProjectionNorm_directory hq hd hc hW hT) (fun _ _ hi => .copy hi)
  have hB : LayerDirectory (fun x => neffRealDispatchFrame wordExponent family constant power
      (neffRealWordExponent constant power x) (neffShapeDegree x) (neffShapeCoefficientBits x)
      (neffShapePrecision x) (workspace x) (clock x)) :=
    hA.routeInto (neffProjectionBoundedDispatch_directory (LayerDirectory.source hA.width) hE hF
      constant power hq hd hc (hp.add (.constant 1)) hA.width.size_unary
      (neffNormalizedCoordinatePorts_directory hq)) (fun _ _ hi => .copy hi)
  have hFill := neffRealFill_directory hB hq hd
  let N := DirectoryNat.twoPow hq
  exact neffRoundingBank_directory hFill hq (neffRealRoundingWidth_directory constant power) hp hd
    ((hc.add hp).add (.constant 5)) (N.add (.constant 1))
    ((DirectoryNat.constant 1).add ((DirectoryNat.constant 3).mul N))

/-- The composed circuit has depth polynomial in the shape length. -/
theorem neffRealRootStages_depth_unary {wordExponent : List Bool → ℕ}
    {family : List Bool → LayerSchedule} {constant power : ℕ}
    (hSpec : ∀ s : NeffRealSplitShape,
      let b := constant * s.parameterSize ^ power
      wordExponent s.encode ≤ b ∧ (family s.encode).depth ≤ b ∧ (family s.encode).width ≤ 2 ^ b)
    {workspace clock : List Bool → ℕ} (hT : UnaryFn clock)
    (hClock : ∀ x, (neffMaskedLayerArm (neffNormalizedRawMask (neffRealWordExponent constant power
      x)).width (neffNormalizedCoordinatePayload (neffRealWordExponent constant power x))
      (neffNormalizedCoordinateArm (neffRealWordExponent constant power x) 0
        (neffNormalizedProjectionWorker (neffRealWordExponent constant power x) (neffShapeDegree x)
          (neffShapeCoefficientBits x) 0)) (.copy 0)).depth ≤ clock x) :
    UnaryFn (fun x => (neffRealRootStages wordExponent family constant power workspace clock
      x).depth) := by
  have hq := neffRealWordExponent_unary constant power
  have hd := neffShapeDegree_directory
  have hc := neffShapeCoefficientBits_directory
  have hp := neffShapePrecision_directory
  let q := neffRealWordExponent constant power
  let b x := neffProjectionUniformSplitBound constant power (neffShapeDegree x)
    (neffShapeCoefficientBits x) (neffShapePrecision x + 1)
  let e x := (neffShapeDegree x).size
  -- the dense import and the normalization
  have hDense : UnaryFn (fun x => (neffDensePrefixSchedule (q x) (neffShapeDegree x)
      (neffShapeCoefficientBits x)).depth) :=
    (((UnaryFn.const 2).mul hq).add (.const 18)).of_eq (fun x => (neffRealDense_depth _ _ _).symm)
  have hNorm := neffProjectionNorm_depth_unary (cap := neffShapeDegree)
    (bits := neffShapeCoefficientBits) (workspace := workspace) hq hT hClock
  let A x := neffRealNormalizedFrame (q x) (neffShapeDegree x) (neffShapeCoefficientBits x)
    (workspace x) (clock x)
  have hA : UnaryFn (fun x => (A x).depth) :=
    (hDense.add ((UnaryFn.const 1).add hNorm)).of_eq (fun x => (routeInto_depth _ _ _).symm)
  -- the dispatch has the common clock of its arms
  have hDispatch (x : List Bool) :
      (neffProjectionBoundedDispatch (bitSource (A x).width) wordExponent family constant power
        (q x) (neffShapeDegree x) (neffShapeCoefficientBits x) (neffShapePrecision x + 1)
        (A x).width.size (neffNormalizedCoordinatePorts (q x))).depth =
        neffProjectionDispatchClock (b x) (e x) (q x) + (e x + e x) + 3 := by
    have hCodes : neffShapeDegree x < 2 ^ e x := Nat.size_le.mp le_rfl
    have hSize : (A x).width ≤ 2 ^ (A x).width.size := (Nat.size_le.mp le_rfl).le
    obtain ⟨hWorkspace, hClk⟩ := neffProjectionDispatchArm_bounds (A x).width hSpec (e x) (q x)
      (neffShapeDegree x) (neffShapeCoefficientBits x) (neffShapePrecision x + 1)
      (A x).width.size hCodes hSize (neffNormalizedCoordinatePorts (q x)) 0
    have h := (neffProjectionDispatch_resource (bitSource (A x).width) wordExponent family (e x)
      (q x) (neffShapeDegree x) (neffShapeCoefficientBits x) (neffShapePrecision x + 1)
      (neffProjectionDispatchWorkspace (A x).width.size (b x) (e x) (q x))
      (neffProjectionDispatchClock (b x) (e x) (q x)) (neffNormalizedCoordinatePorts (q x))
      hWorkspace hClk).2.2.1
    rw [Nat.zero_add] at h
    exact h
  have hB := neffProjectionUniformSplitBound_unary constant power hd hc (hp.add (.constant 1))
  have hClockD : UnaryFn (fun x => neffProjectionDispatchClock (b x) (e x) (q x) + (e x + e x)
      + 3) :=
    ((neffProjectionDispatchClock_unary hB hd.size_unary hq).add
      (hd.size_unary.add hd.size_unary)).add (.const 3)
  let B x := neffRealDispatchFrame wordExponent family constant power (q x) (neffShapeDegree x)
    (neffShapeCoefficientBits x) (neffShapePrecision x) (workspace x) (clock x)
  have hBd : UnaryFn (fun x => (B x).depth) :=
    (hA.add ((UnaryFn.const 1).add hClockD)).of_eq (fun x => by
      change _ = (A x).depth + (1 + _)
      rw [hDispatch x])
  -- filling adds two layers and rounding has unary depth
  let F x := neffRealFill (B x) (q x) (neffShapeDegree x)
  have hF : UnaryFn (fun x => (F x).depth) :=
    (hBd.add (.const 2)).of_eq (fun x => by
      change _ = (B x).depth + (1 + 0) + (1 + 0)
      omega)
  exact neffRoundingBank_depth_unary hF hq

end RelativizedClasses
