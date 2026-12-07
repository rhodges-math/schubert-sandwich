import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Moment.SplitFrame

/-! # Evaluate the exact directed splitting contour and its normalization -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- The three side arms use a single polynomial and vertex packet. -/
noncomputable abbrev splitMomentSideSum (q termDepth pDegree rDegree order panelDepth denominator
    precision samples : ℕ) :
    LayerSchedule :=
  let ray := contourRaySumSchedule q termDepth pDegree rDegree order panelDepth denominator
    precision samples
  contourOrientedSum q ray (contourVerticalSumSchedule q termDepth pDegree rDegree order) ray

/-- Build the packet, integrate the three sides and multiply by the normalization. -/
noncomputable abbrev fractionSplitMomentSchedule (q termDepth pDegree rDegree order panelDepth
    denominator precision samples
    piDepth piPrecision : ℕ) (right : Bool) : LayerSchedule :=
  let V := splitMomentVertexFrame q panelDepth denominator precision samples right
  let S := splitMomentSideSum q termDepth pDegree rDegree order panelDepth denominator
    precision samples
  let A := V.routeInto S AddressedGate.copy
  let N := (machinContourNormalizerSchedule q piDepth piPrecision).ignoreLiterals A.literalCount
  combineGaussianFractions q .mul A N

private theorem splitMomentSideSum_eval {q termDepth pDegree rDegree order panelDepth denominator
    precision samples : ℕ}
    (hq : 4 ≤ q) (ht : termDepth ≤ q) (ho' : order + 1 ≤ 2 ^ termDepth)
    (hn₀ : panelDepth ≤ q) (hn₁ : samples + 1 ≤ 2 ^ panelDepth)
    (hp : pDegree < taylorBankHalf q) (hr : rDegree < taylorBankHalf q)
    (ho : order < taylorBankHalf q) (hproduct : order * rDegree < taylorBankHalf q)
    (p r : GaussianScaledPolynomial) (a b c : GaussianFraction)
    (hp' : p.numerator.natDegree ≤ pDegree) (hr' : r.numerator.natDegree ≤ rDegree) (hden : 0
      < denominator)
    (hleft : ∀ j < samples + 1, r.value.eval
      (fractionContourPoint a b (fractionRayParameter denominator hden precision samples
        j)).value ≠ 0)
    (hvertical : ∀ j : ℕ, j < 16 → r.value.eval
      (fractionContourPoint b c (GaussianFraction.realQuotient j 16 (by decide))).value ≠ 0)
    (hright : ∀ j < samples + 1, r.value.eval
      (fractionContourPoint a c (fractionRayParameter denominator hden precision samples
        j)).value ≠ 0)
    (i : Fin (F q)) :
    (splitMomentSideSum q termDepth pDegree rDegree order panelDepth denominator precision
      samples).circuit.eval
      (contourVertexInputs p r (contourPointOperands a b c)) i =
      gaussianFractionRecordBits
        (((fractionContourPanelSum p r a b (samples + 1) pDegree rDegree order
            (fractionRayParameter denominator hden precision samples)).add
          (fractionContourPanelSum p r b c 16 pDegree rDegree order
            (fun j : ℕ => GaussianFraction.realQuotient j 16 (by decide)))).add
          (fractionContourPanelSum p r a c (samples + 1) pDegree rDegree order
            (fractionRayParameter denominator hden precision samples)).neg) i := by
  have hq' := (by decide : 3 ≤ 2 ^ (4 : ℕ)).trans (Nat.pow_le_pow_right (by decide) hq)
  have hq₂ : 2 ≤ q := by omega
  have left := contourRaySumSchedule_eval hq₂ ht ho' hn₀ hn₁ hp hr ho hproduct hden p r a b
    hp' hr' hleft
  have last := contourRaySumSchedule_eval hq₂ ht ho' hn₀ hn₁ hp hr ho hproduct hden p r a c
    hp' hr' hright
  have vert := contourVerticalSumSchedule_eval hq ht ho' hp hr ho hproduct p r b c hp' hr' hvertical
  have main := contourOrientedSum_eval
    (L := contourRaySumSchedule q termDepth pDegree rDegree order panelDepth denominator
      precision samples)
    (V := contourVerticalSumSchedule q termDepth pDegree rDegree order)
    (R := contourRaySumSchedule q termDepth pDegree rDegree order panelDepth denominator
      precision samples)
    hq' p r (contourPointOperands a b c)
    (fractionContourPanelSum p r a b (samples + 1) pDegree rDegree order
      (fractionRayParameter denominator hden precision samples))
    (fractionContourPanelSum p r b c 16 pDegree rDegree order
      (fun j : ℕ => GaussianFraction.realQuotient j 16 (by decide)))
    (fractionContourPanelSum p r a c (samples + 1) pDegree rDegree order
      (fractionRayParameter denominator hden precision samples))
    rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ i
  · rw [LayerSchedule.eval_eq_contents] at main ⊢
    exact main
  · intro k
    have e := left k
    rw [LayerSchedule.eval_eq_contents] at e ⊢
    exact e
  · intro k
    have e := vert k
    rw [LayerSchedule.eval_eq_contents] at e ⊢
    exact e
  · intro k
    have e := last k
    rw [LayerSchedule.eval_eq_contents] at e ⊢
    exact e

/-- `fractionSplitMoment` with its local definitions expanded. -/
theorem fractionSplitMoment_unfold (p r : GaussianScaledPolynomial) (right : Bool)
    (center slope : GaussianFraction) (denominator : ℕ) (h : 0 < denominator)
    (precision samples pDegree qDegree order piTerms piDepth : ℕ) :
    fractionSplitMoment p r right center slope denominator h precision samples pDegree qDegree order
      piTerms piDepth =
      (((fractionContourPanelSum p r center
          (fractionSplitVertex right (!right) center (fractionGeometricRadius denominator h
            precision samples) slope)
          (samples + 1) pDegree qDegree order (fractionRayParameter denominator h precision
            samples)).add
        (fractionContourPanelSum p r
          (fractionSplitVertex right (!right) center (fractionGeometricRadius denominator h
            precision samples) slope)
          (fractionSplitVertex right right center (fractionGeometricRadius denominator h precision
            samples) slope)
          16 pDegree qDegree order (fun j : ℕ => GaussianFraction.realQuotient j 16
            (by decide)))).add
        (fractionContourPanelSum p r center
          (fractionSplitVertex right right center (fractionGeometricRadius denominator h precision
            samples) slope)
          (samples + 1) pDegree qDegree order (fractionRayParameter denominator h precision
            samples)).neg).mul
        ((GaussianFraction.ofInt 0 2).mul (machinPiFraction piTerms piDepth)).inv := rfl

/-- Pointwise form of `eval_routeInto` for a copy route; it avoids unifying the route's binder
types. -/
theorem eval_routeInto_copy_pt {source target : LayerSchedule} (input : Fin source.literalCount
    → Bool)
    (next : Fin target.literalCount → Bool)
    (h : ∀ i : Fin target.literalCount, source.contents input source.depth i.val = next i)
    (i : Fin target.resultCount) :
    (source.routeInto target AddressedGate.copy).circuit.eval input i = target.circuit.eval
      next i :=
  LayerSchedule.eval_routeInto _ input next (by funext k; exact h k) i

/-- The oriented side sum at the generated vertices. -/
theorem fractionSplitMoment_sides_eval
    {q termDepth pDegree rDegree order panelDepth denominator precision samples : ℕ}
    (hq : 4 ≤ q) (ht : termDepth ≤ q) (ho' : order + 1 ≤ 2 ^ termDepth)
    (hn₀ : panelDepth ≤ q) (hn₁ : samples + 1 ≤ 2 ^ panelDepth)
    (hp : pDegree < taylorBankHalf q) (hr : rDegree < taylorBankHalf q)
    (ho : order < taylorBankHalf q) (hproduct : order * rDegree < taylorBankHalf q)
    (p r : GaussianScaledPolynomial) (right : Bool) (center slope : GaussianFraction)
    (x slopeValue : ℚ) (hc : center.value = algebraMap ℚ GaussianRational x)
    (hs : slope.value = algebraMap ℚ GaussianRational slopeValue)
    (hp' : p.numerator.natDegree ≤ pDegree) (hr' : r.numerator.natDegree ≤ rDegree) (hden : 0
      < denominator)
    (havoid :
      let triangle := neffSplitTriangle right (x : ℝ)
        (neffGeometricRadius denominator precision samples) (slopeValue : ℝ)
      let poly := r.value.map GaussianRational.toComplex
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        poly.eval (contourPoint triangle.first triangle.second t) ≠ 0 ∧
          poly.eval (contourPoint triangle.second triangle.third t) ≠ 0 ∧
          poly.eval (contourPoint triangle.first triangle.third t) ≠ 0) (j : Fin (F q)) :
    ((splitMomentVertexFrame q panelDepth denominator precision samples right).routeInto
      (splitMomentSideSum q termDepth pDegree rDegree order panelDepth denominator precision
        samples)
      AddressedGate.copy).circuit.eval (splitMomentInputs p r center slope) j =
      gaussianFractionRecordBits
        (((fractionContourPanelSum p r center
            (fractionSplitVertex right (!right) center (fractionGeometricRadius denominator hden
              precision samples) slope)
            (samples + 1) pDegree rDegree order (fractionRayParameter denominator hden precision
              samples)).add
          (fractionContourPanelSum p r
            (fractionSplitVertex right (!right) center (fractionGeometricRadius denominator hden
              precision samples) slope)
            (fractionSplitVertex right right center (fractionGeometricRadius denominator hden
              precision samples) slope)
            16 pDegree rDegree order (fun j : ℕ => GaussianFraction.realQuotient j 16
              (by decide)))).add
          (fractionContourPanelSum p r center
            (fractionSplitVertex right right center (fractionGeometricRadius denominator hden
              precision samples) slope)
            (samples + 1) pDegree rDegree order (fractionRayParameter denominator hden precision
              samples)).neg) j := by
  have hq' := (by decide : 3 ≤ 2 ^ (4 : ℕ)).trans (Nat.pow_le_pow_right (by decide) hq)
  obtain ⟨hleft, hvers, hright⟩ := fractionSplitMoment_panels_nonzero r.value right center slope
    x slopeValue hc hs hden precision samples havoid
  exact (eval_routeInto_copy_pt
      (source := splitMomentVertexFrame q panelDepth denominator precision samples right)
      (target := splitMomentSideSum q termDepth pDegree rDegree order panelDepth denominator
        precision samples)
      (splitMomentInputs p r center slope)
      (contourVertexInputs p r (contourPointOperands center
        (fractionSplitVertex right (!right) center (fractionGeometricRadius denominator hden
          precision samples) slope)
        (fractionSplitVertex right right center (fractionGeometricRadius denominator hden precision
          samples) slope)))
      (fun i => splitMomentVertexFrame_load hq' (by omega) hden right p r center slope i) j).trans
    (splitMomentSideSum_eval hq ht ho' hn₀ hn₁ hp hr ho hproduct p r center _ _ hp' hr' hden
      hleft hvers hright j)

/-- The ignored-literal Machin normalizer. -/
theorem fractionSplitMoment_normal_eval {q piDepth piPrecision length : ℕ} (hq : 4 ≤ q)
    (hpiDepth : piDepth ≤ q) (hpiCount : piPrecision + 2 ≤ 2 ^ piDepth)
    (hpiWidth : 2 * (piPrecision + 2) + 1 < 2 ^ q) (input : Fin length → Bool) (j : Fin (F q)) :
    ((machinContourNormalizerSchedule q piDepth piPrecision).ignoreLiterals length).circuit.eval
      input j =
      gaussianFractionRecordBits ((GaussianFraction.ofInt 0 2).mul (machinPiFraction (piPrecision +
        2) piDepth)).inv j := by
  have hq' := (by decide : 3 ≤ 2 ^ (4 : ℕ)).trans (Nat.pow_le_pow_right (by decide) hq)
  exact ((machinContourNormalizerSchedule q piDepth piPrecision).ignoreLiterals_eval rfl
    input j).trans
    (machinContourNormalizerSchedule_eval hq' hpiDepth hpiCount hpiWidth _ j)

/-- The evaluated words encode exactly the contour moment used by the Newton recovery. -/
theorem fractionSplitMomentSchedule_eval
    {q termDepth pDegree rDegree order panelDepth denominator precision samples piDepth
      piPrecision : ℕ}
    (hq : 4 ≤ q) (ht : termDepth ≤ q) (ho' : order + 1 ≤ 2 ^ termDepth)
    (hn₀ : panelDepth ≤ q) (hn₁ : samples + 1 ≤ 2 ^ panelDepth)
    (hp : pDegree < taylorBankHalf q) (hr : rDegree < taylorBankHalf q)
    (ho : order < taylorBankHalf q) (hproduct : order * rDegree < taylorBankHalf q)
    (hpiDepth : piDepth ≤ q) (hpiCount : piPrecision + 2 ≤ 2 ^ piDepth)
    (hpiWidth : 2 * (piPrecision + 2) + 1 < 2 ^ q)
    (p r : GaussianScaledPolynomial) (right : Bool) (center slope : GaussianFraction)
    (x slopeValue : ℚ) (hc : center.value = algebraMap ℚ GaussianRational x)
    (hs : slope.value = algebraMap ℚ GaussianRational slopeValue)
    (hp' : p.numerator.natDegree ≤ pDegree) (hr' : r.numerator.natDegree ≤ rDegree) (hden : 0
      < denominator)
    (havoid :
      let triangle := neffSplitTriangle right (x : ℝ)
        (neffGeometricRadius denominator precision samples) (slopeValue : ℝ)
      let poly := r.value.map GaussianRational.toComplex
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        poly.eval (contourPoint triangle.first triangle.second t) ≠ 0 ∧
          poly.eval (contourPoint triangle.second triangle.third t) ≠ 0 ∧
          poly.eval (contourPoint triangle.first triangle.third t) ≠ 0) (i : Fin (F q)) :
    (fractionSplitMomentSchedule q termDepth pDegree rDegree order panelDepth denominator
      precision samples
      piDepth piPrecision right).circuit.eval (splitMomentInputs p r center slope) i =
      gaussianFractionRecordBits (fractionSplitMoment p r right center slope denominator hden
        precision samples
        pDegree rDegree order (piPrecision + 2) piDepth) i := by
  have hq' := (by decide : 3 ≤ 2 ^ (4 : ℕ)).trans (Nat.pow_le_pow_right (by decide) hq)
  rw [fractionSplitMoment_unfold]
  have main := combineGaussianFractions_eval
    (A := (splitMomentVertexFrame q panelDepth denominator precision samples right).routeInto
      (splitMomentSideSum q termDepth pDegree rDegree order panelDepth denominator precision
        samples)
      AddressedGate.copy)
    (B := (machinContourNormalizerSchedule q piDepth piPrecision).ignoreLiterals
      ((splitMomentVertexFrame q panelDepth denominator precision samples right).routeInto
        (splitMomentSideSum q termDepth pDegree rDegree order panelDepth denominator
          precision samples)
        AddressedGate.copy).literalCount)
    hq' rfl rfl rfl (splitMomentInputs p r center slope) _ _ .mul
    (fractionSplitMoment_sides_eval hq ht ho' hn₀ hn₁ hp hr ho hproduct p r right center
      slope x slopeValue
      hc hs hp' hr' hden havoid)
    (fractionSplitMoment_normal_eval hq hpiDepth hpiCount hpiWidth _) (fun h => by cases h) i
  rw [LayerSchedule.eval_eq_contents] at main ⊢
  exact main

/-- The full moment stage keeps the shape of the Taylor contour and Machin normalization. -/
theorem fractionSplitMomentDirectory
    {q termDepth pDegree rDegree order panelDepth denominator precision samples piDepth piPrecision
      : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn termDepth) (hp : DirectoryNat pDegree) (hr : DirectoryNat
      rDegree)
    (ho : DirectoryNat order) (ht' : UnaryFn panelDepth) (hden : DirectoryNat denominator)
    (hprec : DirectoryNat precision) (hn : DirectoryNat samples) (hpi : UnaryFn piDepth)
    (hπ : DirectoryNat piPrecision) (right : Bool) :
    LayerDirectory (fun w => fractionSplitMomentSchedule (q w) (termDepth w) (pDegree w)
      (rDegree w) (order w)
      (panelDepth w) (denominator w) (precision w) (samples w) (piDepth w) (piPrecision w)
        right) := by
  let S := splitMomentVertexFrameDirectory hq ht' hden hprec hn right
  let ray := contourRaySumDirectory hq ht hp hr ho ht' hden hprec hn
  let sides := contourOrientedSumDirectory hq ray (contourVerticalSumDirectory hq ht hp hr ho) ray
  let A := S.routeInto sides (route := fun _ => AddressedGate.copy) (fun {_shape _layer _wire} _ _ i
    => DirectoryGate.copy i)
  let B := (machinContourNormalizerDirectory hq hpi hπ).ignoreLiterals A.literalCount
  exact combineGaussianFractionsDirectory hq .mul A B

end RelativizedClasses
