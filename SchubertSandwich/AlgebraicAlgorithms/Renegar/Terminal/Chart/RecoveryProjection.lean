import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.AugmentedGuardedTarskiFrame

/-! # The packed projection family supplies sparse truth moments at any base -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial Polynomial

/-- Evaluate the signs of all augmented projection polynomials at the specified base point. -/
noncomputable def samplingAugmentedProjectedSigns {w m n b : ℕ} (e : Fin w ≃ Fin n ⊕ Fin b)
    (g : Fin m → MvPolynomial (Fin w) ℤ) (d : ℕ) (base : Fin b → ℝ) :
    Fin ((samplingProjectionOrdinal m n d).size + (sparseProjectionOrdinal m n d).size) →
      SignType :=
  fun i => SignType.sign (samplingBaseEval base (augmentedProjectedFamily e g d i))

/-- A chart query and Sturm site select the corresponding Sturm projection column. -/
theorem augmentedProjectedFamily_sturm {w m n b d : ℕ} (e : Fin w ≃ Fin n ⊕ Fin b)
    (g : Fin m → MvPolynomial (Fin w) ℤ) (s : SamplingShape m n d)
    (query : Fin (augmentedSturmChartQueryCount m n d))
    (site : SturmProjectionSite (2 ^ samplingTarskiAddressExponent n d)) :
    let G := fun j => splitBlockPolynomial e (g j)
    augmentedProjectedFamily e g d (samplingAugmentedSturmIndex s query site) =
      sturmProjectionColumn (sampleParameterPolynomial G s) (samplingRootSparsePolynomial G s
        query) site := by
  intro G
  unfold augmentedProjectedFamily samplingAugmentedSturmIndex
  rw [Fin.addCases_right]
  let o := (sparseProjectionOrdinal m n d).index
  let a := o.symm (o (s, query, site))
  change sturmProjectionColumn (sampleParameterPolynomial G a.1)
    (samplingRootSparsePolynomial G a.1 a.2.1) a.2.2 = _
  rw [show a = (s, query, site) from o.symm_apply_apply _]

/-- Read the correct sign of a Sturm projection column at its address in the augmented profile. -/
theorem samplingAugmentedProjectedSigns_at {w m n b d : ℕ} (e : Fin w ≃ Fin n ⊕ Fin b)
    (g : Fin m → MvPolynomial (Fin w) ℤ) (base : Fin b → ℝ) (read : ℕ → Bool) (start : ℕ)
    (hRead : ∀ bit : Fin (1 + 2 * ((samplingProjectionOrdinal m n d).size + (sparseProjectionOrdinal
      m n d).size)),
      read (start + bit.val) = qeRetainedRowBits (samplingAugmentedProjectedSigns e g d base) bit)
    (s : SamplingShape m n d) (query : Fin (augmentedSturmChartQueryCount m n d))
    (site : SturmProjectionSite (2 ^ samplingTarskiAddressExponent n d)) :
    let G := fun j => splitBlockPolynomial e (g j)
    let chart := ((samplingShapeOrdinal m n d).index s).val
    let column := samplingAugmentedSturmStart m n d chart query.val +
      ((sturmProjectionSiteOrdinal (2 ^ samplingTarskiAddressExponent n d)).index site).val
    SturmProjectionSignAt read start column (SignType.sign (samplingBaseEval base
      (sturmProjectionColumn (sampleParameterPolynomial G s) (samplingRootSparsePolynomial G s
        query) site))) := by
  intro G chart column
  let signs := samplingAugmentedProjectedSigns e g d base
  let i := samplingAugmentedSturmIndex s query site
  have hi : column = i.val := (samplingAugmentedSturmIndex_address s query site).symm
  have tag (j : Fin 2) : read (sturmProjectionSignAddress start i.val j.val) =
      decide (signs i = if j.val = 0 then .pos else .zero) := by
    let k : Fin (1 + 2 * ((samplingProjectionOrdinal m n d).size + (sparseProjectionOrdinal
      m n d).size)) :=
      ⟨1 + (2 * i.val + j.val), by have := i.isLt; have := j.isLt; omega⟩
    have h := (hRead k).trans (qeRetainedRowBits_tag signs i j)
    simpa only [k, sturmProjectionSignAddress, Nat.add_assoc] using h
  have hSign : signs i = SignType.sign (samplingBaseEval base
      (sturmProjectionColumn (sampleParameterPolynomial G s) (samplingRootSparsePolynomial G s
        query) site)) :=
    congrArg (fun p => SignType.sign (samplingBaseEval base p)) (augmentedProjectedFamily_sturm
      e g s query site)
  rw [hi, ← hSign]
  exact ⟨tag 0, tag 1⟩

private theorem chartEndpointInput_of_signs {K : Type*} [CommRing K] {m n d : ℕ}
    (f : K →+* ℝ) (G : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d)
    (query : Fin (augmentedSturmChartQueryCount m n d)) (read : ℕ → Bool) (base start : ℕ)
    (hSign : ∀ site : SturmProjectionSite (2 ^ samplingTarskiAddressExponent n d),
      SturmProjectionSignAt read base
        (start + ((sturmProjectionSiteOrdinal (2 ^ samplingTarskiAddressExponent n d)).index
          site).val)
        (SignType.sign (f (sturmProjectionColumn
          (sampleParameterPolynomial G s) (samplingRootSparsePolynomial G s query) site)))) :
    let e := samplingTarskiAddressExponent n d
    let p := sampleParameterPolynomial G s
    let g := samplingRootSparsePolynomial G s query
    let a := SymbolicSturmRow.ofPolynomial p
    let b := SymbolicSturmRow.ofPolynomial g
    let tags := SymbolicSturmRow.tarskiTags (p.map f) (g.map f)
    let A := a.tarskiFirst b tags
    let B := a.tarskiSecond b tags
    ∀ hp : p.map f ≠ 0,
      let key := sturmPreprocessKeyOfTags (p.map f) (g.map f) (samplingTarskiTags_fit f G s
        query hp)
      ((A.specialize f).natDegree < 2 ^ e ∧ (B.specialize f).natDegree < 2 ^ e) ∧
        ∀ arm : Fin (2 ^ (e + e)),
          SturmEndpointSignReads f A B (arm.val / 2 ^ e) (arm.val % 2 ^ e) (2 ^ e)
            (sturmEndpointAddressColumns e start (sturmPreprocessKeyAddress key).val arm.val)
              read base := by
  intro e p g a b tags A B hp key
  let N := 2 ^ e
  let hFit := samplingTarskiTags_fit f G s query hp
  refine ⟨SymbolicSturmRow.tarskiEndpointDegrees_fit f p g (Nat.two_pow_pos e) hp hFit, ?_⟩
  intro arm
  let i := arm.cast (show 2 ^ (e + e) = N * N from pow_add 2 e e)
  let j : Fin N := ⟨i.val / N, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr i.isLt⟩
  let k : Fin N := ⟨i.val % N, Nat.mod_lt _ (Nat.two_pow_pos e)⟩
  let column (site : SturmProjectionSite N) := start + ((sturmProjectionSiteOrdinal N).index
    site).val
  have hColumn : sturmEndpointAddressColumns e start (sturmPreprocessKeyAddress key).val arm.val =
      augmentedSturmEndpointColumns (Nat.two_pow_pos e) column key.1 j k :=
    sturmEndpointAddressColumns_at start key arm
  rw [hColumn]
  have h := augmentedSturmEndpointColumns_input (Nat.two_pow_pos e) f p g column key.1 j k
    read hSign
  have hTags : key.1.tags = tags := SymbolicSturmRow.TarskiTags.tags_bounded _ hFit
  rw [hTags] at h
  exact h

/-- Every word carries its sparse Tarski moment, with zeros in the padded suffix. -/
theorem augmentedProjectedChart_sparseWords {w m n b d q t : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → MvPolynomial (Fin w) ℤ) (base : Fin b → ℝ)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool) (rowStart : ℕ)
    (hRead : ∀ bit : Fin (1 + 2 * ((samplingProjectionOrdinal m n d).size + (sparseProjectionOrdinal
      m n d).size)),
      source.contents input source.depth (rowStart + bit.val) =
        qeRetainedRowBits (samplingAugmentedProjectedSigns e g d base) bit)
    (s : SamplingShape m n d) (query : Fin (2 ^ t)) (bit : Fin (2 ^ q)) :
    let G := fun j => splitBlockPolynomial e (g j)
    let tests := fun i : Fin (sparseProjectionTestCount m n d) =>
      samplingRootTestPolynomial G s ((samplingSparseTestOrdinal m n d).index.symm i)
    let f := samplingBaseEval base
    let p := sampleParameterPolynomial G s
    let chart := ((samplingShapeOrdinal m n d).index s).val
    let T := augmentedSturmChartWordFrame source m n d q t rowStart chart
    T.contents input T.depth (query.val * 2 ^ q + bit.val) =
      modularBit (sturmSparseMomentWords (D := sampleFactorBound n d) f p tests q t query) bit := by
  intro G tests f p chart T
  let V := bitSource source.width
  let args : Fin V.literalCount → Bool := fun j => source.contents input source.depth j.val
  have hOld : V.contents args V.depth = source.contents input source.depth :=
    sturmCopySource_contents source input
  refine (augmentedSturmChartWordFrame_read source m n d q t rowStart chart input query bit).trans
    ((augmentedSturmChartWordBank_read V m n d q t rowStart chart args query bit).trans ?_)
  by_cases h : query.val < augmentedSturmChartQueryCount m n d
  · let j : Fin (augmentedSturmChartQueryCount m n d) := ⟨query.val, h⟩
    let g' := samplingRootSparsePolynomial G s j
    let a := samplingTarskiAddressExponent n d
    let start := samplingAugmentedSturmStart m n d chart
    let columns := fun k => sturmEndpointAddressColumns a (start k)
    have hSign (site : SturmProjectionSite (2 ^ a)) :
        SturmProjectionSignAt (V.contents args V.depth) rowStart (start query.val +
          ((sturmProjectionSiteOrdinal (2 ^ a)).index site).val)
          (SignType.sign (f (sturmProjectionColumn p g' site))) :=
      samplingAugmentedProjectedSigns_at e g base (V.contents args V.depth) rowStart
        (fun k => (congrFun hOld (rowStart + k.val)).trans (hRead k)) s j site
    have hWord := guardedTarskiWordBank_reads f p g' V (e := a) rowStart start columns
      args query bit (samplingTarskiTags_fit f G s j) hSign
      (chartEndpointInput_of_signs f G s j (V.contents args V.depth) rowStart (start
        query.val) hSign)
    rw [ite_eq_left h, sturmSparseMomentWords, dite_eq_left h]
    refine hWord.trans ?_
    by_cases hp : p.map f = 0
    · simp [hp, determinantRealQuery, modularBit]
    · exact ite_eq_left hp
  · rw [ite_eq_right h, sturmSparseMomentWords, dite_eq_right h]
    simp [modularBit]

end PolynomialSystems
