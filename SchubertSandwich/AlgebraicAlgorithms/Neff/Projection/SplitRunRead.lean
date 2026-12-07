import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.SplitRun
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Construction.Records

/-! # The fixed split arm returns the ordered projection approximants -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The original split word bounds the real coordinate and its positive denominator. -/
def NeffLeafMagnitudeFits (q₀ : ℕ) (u : GaussianFraction) : Prop :=
  u.real.natAbs < 2 ^ (2 ^ q₀ - 1) ∧ u.denominator < 2 ^ (2 ^ q₀ - 1)

/-- A verified arm presents ordered padded records with their original magnitude bounds. -/
def NeffProjectionSplitRunReads (p : Polynomial ℤ) (q q₀ height degree width precision : ℕ)
    (read : ℕ → Bool) : Prop :=
  ∃ values : List GaussianFraction,
    values.map (fun u => u.value.re) = neffIntegralRealRootList p width precision ∧
    values.length ≤ degree ∧ values.length < 2 ^ q ∧
    (∀ u ∈ values, u.imag = 0 ∧ NeffLeafFieldsFit q u ∧ NeffLeafMagnitudeFits q₀ u) ∧
    (∀ bit : Fin (2 ^ q), read bit.val = values.length.testBit bit.val) ∧
    ∀ (row : Fin (2 ^ height)) (bit : Fin (neffRealSplitRecordWidth q)),
      read (2 ^ q + (row.val * neffRealSplitRecordWidth q + bit.val)) =
        neffRealSplitRecordBit values[row.val]? bit

private theorem leafFieldsFit_of_le {q₀ q : ℕ} {u : GaussianFraction} (hle : q₀ ≤ q)
    (h : NeffLeafFieldsFit q₀ u) : NeffLeafFieldsFit q u := by
  have hExp : 2 ^ q₀ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hle
  have hPow : (2 : ℤ) ^ (2 ^ q₀ - 1) ≤ 2 ^ (2 ^ q - 1) :=
    pow_le_pow_right₀ (by decide) (Nat.sub_le_sub_right hExp 1)
  have step (z : ℤ) (hz : signedWordFits (2 ^ q₀) z) : signedWordFits (2 ^ q) z :=
    ⟨(neg_le_neg hPow).trans hz.1, hz.2.trans_le hPow⟩
  exact ⟨step _ h.1, step _ h.2.1, step _ h.2.2⟩

/-- A certified real split family supplies a genuine static projection arm. Its common word cap
is separate from the split family and is fixed before any coefficient words are read. -/
theorem neffProjectionSplitRun_verified (hSplit : NeffRealSplitSchedule) :
    ∃ (wordExponent : List Bool → ℕ) (family : List Bool → LayerSchedule) (constant power : ℕ),
      UnaryFn wordExponent ∧ LayerDirectory family ∧ 0 < constant ∧
      (∀ s : NeffRealSplitShape,
        let cap := constant * s.parameterSize ^ power
        wordExponent s.encode ≤ cap ∧ (family s.encode).depth ≤ cap ∧
          (family s.encode).width ≤ 2 ^ cap) ∧
      ∀ (source : LayerSchedule) (q degree normalized width precision numBase stride denBase : ℕ)
        (p : Polynomial ℤ), p ≠ 0 → p.natDegree = degree →
        (neffProjectionFactor p).natDegree = normalized →
        (∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ width) →
        ∀ input : Fin source.literalCount → Bool,
          let s := neffProjectionArmShape degree normalized width precision
          let q₀ := wordExponent s.encode
          let S := neffProjectionSplitRun source wordExponent family q degree normalized width
            precision numBase stride denBase
          q₀ ≤ q →
          (∀ (i bit : Fin (2 ^ q₀)),
            source.contents input source.depth (numBase + (i.val * stride + bit.val)) =
              modularBit ((neffProjectionSplitNumerator p).coeff i.val : Word q₀) bit) →
          (∀ bit : Fin (2 ^ q₀), source.contents input source.depth (denBase + bit.val) =
            modularBit (p.leadingCoeff.natAbs : Word q₀) bit) →
          NeffProjectionSplitRunReads p q q₀ s.treeDepth normalized width precision
            (S.contents input S.depth) := by
  obtain ⟨wordExponent, family, constant, power, hExponent, hFamily, hPos, hSplit⟩ := hSplit
  refine ⟨wordExponent, family, constant, power, hExponent, hFamily, hPos, ?_, ?_⟩
  · intro s
    obtain ⟨_, _, _, _, hQ, hDepth, hWidth, _⟩ := hSplit s
    exact ⟨hQ, hDepth, hWidth⟩
  · intro source q degree normalized width precision numBase stride denBase
      p hp hDegree hNormalized hHeight input
    subst degree
    subst normalized
    intro s q₀ S hQ hNum hDenWord
    let seed := neffProjectionSplitSeed p hp
    let B := family s.encode
    let A := neffProjectionAttach source B q₀ numBase stride denBase
    let R := neffLeafResize A q₀ q 0 s.leafCount
    obtain ⟨hLiteral, _, hFactorDegree, _, _, _, _, hExact⟩ := hSplit s
    obtain ⟨hFit, _, hGuard, hValid⟩ := neffProjectionSplitSeed_spec hp width precision hHeight
    obtain ⟨records, hDecode, hBounds, hRecords⟩ := hExact seed _ _ hFit hGuard hValid
    have hField (row : Fin s.leafCount) (u : GaussianFraction) (hu : records row = some u) :
        NeffLeafFieldsFit q₀ u := by
      obtain ⟨hImag, hReal, hDen⟩ := hBounds row u hu
      refine neffLeafFieldsFit_of_bounds u hReal ?_ hDen
      rw [hImag]
      exact Nat.two_pow_pos _
    have hD : 0 < p.leadingCoeff.natAbs :=
      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp))
    have hAttach : A.contents input A.depth = B.contents
        (fun k => scaledPolynomialRecordBits seed (Fin.cast hLiteral k)) B.depth :=
      neffProjectionAttach_contents source B hLiteral input (neffProjectionSplitNumerator p)
        hD hNum hDenWord
    have hRaw : NeffLeafRegisterReader (q := q₀) (fun i => A.contents input A.depth (0 + i))
        records := by
      intro row bit
      change A.contents input A.depth (0 + (row.val * neffRealSplitRecordWidth q₀ + bit.val)) = _
      rw [Nat.zero_add, hAttach]
      exact hRecords row bit
    have hResized : NeffLeafRegisterReader (q := q) (R.contents input R.depth) records :=
      neffLeafResize_read (source := A) (base := 0) input records hRaw hField
    have hLen : (neffActiveLeafRecords records).length ≤ (neffProjectionFactor p).natDegree :=
      s.active_count_le seed records hDecode hGuard hValid
    have hLenQ : (neffActiveLeafRecords records).length < 2 ^ q :=
      (hLen.trans_lt hFactorDegree).trans_le (Nat.pow_le_pow_right (by decide) hQ)
    refine ⟨neffActiveLeafRecords records, ?_, hLen, hLenQ, ?_, ?_, ?_⟩
    · change ((List.ofFn records).filterMap id).map (fun u => u.value.re) = _
      rw [List.map_filterMap]
      exact neffProjectionRecords_exact hp width precision hHeight records hDecode
    · intro u hu
      change u ∈ (List.ofFn records).filterMap id at hu
      obtain ⟨record, hMem, hU⟩ := List.mem_filterMap.mp hu
      obtain ⟨row, hRow⟩ := List.mem_ofFn.mp hMem
      have hSome : records row = some u := hRow.trans hU
      exact ⟨(hBounds row u hSome).1, leafFieldsFit_of_le hQ (hField row u hSome),
        (hBounds row u hSome).2⟩
    · exact neffCompactLeaves_count (source := R) input records hResized
    · exact neffCompactLeaves_records (source := R) input records hResized

end RelativizedClasses
