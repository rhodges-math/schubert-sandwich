import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Resources
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Read

/-! # Choose the common dispatcher frame from the split and source bounds -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The cap's binary length enumerates the padded degree pairs, and the maximum
split shape supplies the common workspace and clock. -/
abbrev neffProjectionBoundedDispatch (source : LayerSchedule) (wordExponent : List Bool → ℕ)
    (family : List Bool → LayerSchedule) (constant power q cap width precision sourceExponent : ℕ)
    (ports : NeffProjectionPorts) : LayerSchedule :=
  let b := neffProjectionUniformSplitBound constant power cap width precision
  let e := cap.size
  neffProjectionDispatch source wordExponent family e q cap width precision
    (neffProjectionDispatchWorkspace sourceExponent b e q) (neffProjectionDispatchClock b e q)
    ports

/-- The chosen frame uses only uniform arithmetic on the encoded shape. -/
theorem neffProjectionBoundedDispatch_directory {source : List Bool → LayerSchedule}
    (hSource : LayerDirectory source) {wordExponent : List Bool → ℕ} (hExponent : UnaryFn
      wordExponent)
    {family : List Bool → LayerSchedule} (hFamily : LayerDirectory family) (constant power : ℕ)
    {q cap width precision sourceExponent : List Bool → ℕ} (hQ : UnaryFn q)
    (hCap : DirectoryNat cap) (hWidth : DirectoryNat width) (hPrecision : DirectoryNat precision)
    (hA : UnaryFn sourceExponent) {ports : List Bool → NeffProjectionPorts}
    (hPorts : NeffProjectionPortDirectory ports) :
    LayerDirectory (fun x => neffProjectionBoundedDispatch (source x) wordExponent family
      constant power (q x) (cap x) (width x) (precision x) (sourceExponent x) (ports x)) := by
  let hB := neffProjectionUniformSplitBound_unary constant power hCap hWidth hPrecision
  let hE := hCap.size_unary
  exact neffProjectionDispatch_directory hSource hExponent hFamily hE hQ hCap hWidth hPrecision
    (neffDispatchWorkspace_directory hA hB hE hQ)
    (DirectoryNat.ofUnary (neffProjectionDispatchClock_unary hB hE hQ)) hPorts

/-- With the common exponent chosen in advance, the word-bound hypothesis suffices to instantiate
the matching arm without assumptions on the individual padded workspaces. -/
theorem neffProjectionBoundedDispatch_verified (hSplit : NeffRealSplitSchedule) :
    ∃ (wordExponent : List Bool → ℕ) (family : List Bool → LayerSchedule) (constant power : ℕ),
      UnaryFn wordExponent ∧ LayerDirectory family ∧ 0 < constant ∧
      (∀ s : NeffRealSplitShape,
        let bound := constant * s.parameterSize ^ power
        wordExponent s.encode ≤ bound ∧ (family s.encode).depth ≤ bound ∧
          (family s.encode).width ≤ 2 ^ bound) ∧
      ∀ (source : LayerSchedule) (q cap width precision a : ℕ) (ports : NeffProjectionPorts)
        (p : Polynomial ℤ), p ≠ 0 → (∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ width) →
        ∀ input : Fin source.literalCount → Bool,
          let d := p.natDegree
          let n := (neffProjectionFactor p).natDegree
          let s := neffProjectionArmShape d n width precision
          let q₀ := wordExponent s.encode
          let D := neffProjectionBoundedDispatch source wordExponent family constant power q cap
            width precision a ports
          cap < 2 ^ (2 ^ q) → d ≤ cap → n ≤ cap → source.width ≤ 2 ^ a →
          neffProjectionUniformSplitBound constant power cap width precision ≤ q →
          NeffProjectionObservedDegrees q ports (source.contents input source.depth) d n →
          (∀ (i bit : Fin (2 ^ q₀)), source.contents input source.depth
            (ports.numerator + (i.val * ports.stride + bit.val)) =
              modularBit ((neffProjectionSplitNumerator p).coeff i.val : Word q₀) bit) →
          (∀ bit : Fin (2 ^ q₀), source.contents input source.depth (ports.denominator + bit.val) =
            modularBit (p.leadingCoeff.natAbs : Word q₀) bit) →
          NeffProjectionDispatchReads p q q₀ cap width precision (D.contents input D.depth) := by
  obtain ⟨expo, family, constant, power, hExpo, hFamily, hPos, hSplit, hVerify⟩ :=
    neffProjectionDispatch_verified hSplit
  refine ⟨expo, family, constant, power, hExpo, hFamily, hPos, hSplit, ?_⟩
  intro source q cap width precision a ports p hp hHeight input
    d n s q₀ D hCap hd hn hSource hQ hObserved hNum hDen
  let b := neffProjectionUniformSplitBound constant power cap width precision
  let e := cap.size
  let workspace := neffProjectionDispatchWorkspace a b e q
  let clock := neffProjectionDispatchClock b e q
  have hCodes : cap < 2 ^ e := Nat.size_le.mp le_rfl
  have hQ₀ : q₀ ≤ q :=
    (neffProjectionUniformSplitBound_spec hSplit width precision hd hn).1.trans hQ
  have hArm (i : ℕ) := neffProjectionDispatchArm_bounds source.width hSplit e q cap width
    precision a hCodes hSource ports i
  exact hVerify source e q cap width precision workspace clock ports p hp hHeight input hCodes
    hCap hd hn hQ₀ hObserved (fun i => (hArm i.val).1) (fun i => (hArm i.val).2) hNum hDen

end RelativizedClasses
