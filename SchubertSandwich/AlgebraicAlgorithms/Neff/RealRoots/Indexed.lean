import SchubertSandwich.AlgebraicAlgorithms.Neff.RealRoots.Circuit
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.LayerCompletion
import SchubertSandwich.AlgebraicAlgorithms.Neff.Readout.WordBounds
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.ProofMain

/-! # Indexed approximation of the distinct real roots of an integer polynomial

Neff's real-root algorithm gives one approximation to each distinct real root of an integer
polynomial. The uniform circuit computes all of them, rounded to signed dyadic numbers with
denominator `2 ^ (precision + 2)`, and the indexed machine computes a requested bit of a
requested approximation in polynomial space in the logarithmic input parameters.

## References

* C. A. Neff, *Specified precision polynomial root isolation is in NC*,
  Journal of Computer and System Sciences **48** (1994), 429–463, Algorithm 3.1.
-/

namespace RelativizedClasses

open Complexity Complexity.TM Polynomial PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A uniform circuit family for the rounded real-root list. Each output bit is the
corresponding signed bit of the padded list `neffRealNumerators`. -/
structure NeffRealRootCircuit where
  /-- The circuit is selected by the degree, coefficient width, and requested precision. -/
  schedule : List Bool → LayerSchedule
  /-- The binary description of the layers can be produced from compact gate addresses. -/
  gateDirectory : LayerDirectory schedule
  /-- The constant in the polynomial resource bound. -/
  coefficient : ℕ
  /-- The exponent in the polynomial resource bound. -/
  power : ℕ
  /-- The resource coefficient is positive. -/
  positive : 0 < coefficient
  /-- The dense coefficient stream fills the input wires. -/
  inputFit : ∀ input : RootApproximationData, (schedule input.shape).literalCount =
    input.literals.length
  /-- The output has one signed dyadic pair per slot of the padded list. -/
  outputFit : ∀ input : RootApproximationData, (schedule input.shape).resultCount = input.resultBits
  /-- Depth times address length is polynomial in the binary parameter lengths. -/
  cost : ∀ input : RootApproximationData, readoutWorkspaceScale (schedule input.shape).circuit
    input.shape ≤ coefficient * input.parameterSize ^ power
  /-- Each output bit belongs to the padded list of real-root approximations. -/
  evaluates : ∀ (input : RootApproximationData) (i : Fin input.degree) (imag : Bool)
      (bit : Fin (input.numeratorBits + 1)),
    (schedule input.shape).circuit.eval (input.circuitInputs _ (inputFit input))
      ⟨input.bitIndex i imag bit, by
        change input.bitIndex i imag bit < (schedule input.shape).resultCount
        rw [outputFit]
        exact input.bitIndex_lt i imag bit⟩ =
      (input.neffRealNumerators i).bit imag bit.val

/-- The Boolean circuit specified by the schedule. -/
abbrev NeffRealRootCircuit.family (root : NeffRealRootCircuit) : ParallelBitFamily :=
  fun shape => (root.schedule shape).circuit

/-- Each gate description uses polynomial space in its compact address. -/
theorem NeffRealRootCircuit.directory (root : NeffRealRootCircuit) :
    PolynomialSpaceUniform root.family :=
  polynomialSpaceUniform_of_directoryFP _ root.gateDirectory.answer_mem_FP

/-- The depth and the binary length of the gate count satisfy the resource bound. -/
theorem NeffRealRootCircuit.resources (root : NeffRealRootCircuit) (input : RootApproximationData) :
    let c := root.family input.shape
    max c.depth ((c.depth + 1) * c.width).size ≤
      root.coefficient * input.parameterSize ^ root.power := by
  intro c
  let address := c.addressSpace input.shape.length
  have hpos : 0 < address := by simp [address, ParallelBitCircuit.addressSpace]
  have hdepth : c.depth ≤ (c.depth + 1) * address := by
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpos)
  have hgateCount : (c.depth + 1) * c.width < 2 ^ (c.depth.size + c.width.size) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_size_self _))
      (Nat.lt_size_self _) (Nat.two_pow_pos _)
  have hcount : ((c.depth + 1) * c.width).size ≤ (c.depth + 1) * address := by
    apply ((Nat.size_le.mpr hgateCount).trans ?_)
    exact (show c.depth.size + c.width.size ≤ address by
      unfold address ParallelBitCircuit.addressSpace
      omega).trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  exact (max_le hdepth hcount).trans (root.cost input)

private theorem readoutScale_composition (scale size constant coefficient power spacePower : ℕ)
    (h : scale ≤ coefficient * size ^ power) :
    constant * scale ^ spacePower ≤ (constant * coefficient ^ spacePower) * size ^ (power *
      spacePower) :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans_eq (by rw [mul_pow, pow_mul, mul_assoc])

/-- Indexed parallel-to-space simulation of the certified family. -/
theorem NeffRealRootCircuit.indexed (root : NeffRealRootCircuit) :
    NeffIndexedRealRootApproximation := by
  obtain ⟨k, machine, constant, spacePower, hconstant, reads⟩ := polynomialSpaceIndexedReadout
    root.family root.directory
  refine ⟨RootApproximationData.realRootCount, fun input i => (input.neffRealNumerators i).1, k,
    machine, constant * root.coefficient ^ spacePower, root.power * spacePower,
    Nat.mul_pos hconstant (Nat.pow_pos root.positive), ?_⟩
  intro input
  obtain ⟨hcount, hroots, himag, hfit⟩ := input.neffRealNumerators_spec
  refine ⟨hcount, hroots, fun i => hfit i false, ?_⟩
  intro i bit
  let c := root.family input.shape
  let j : Fin c.resultCount := ⟨input.bitIndex i false bit, by
    change input.bitIndex i false bit < (root.schedule input.shape).resultCount
    rw [root.outputFit]
    exact input.bitIndex_lt i false bit⟩
  let literals := input.circuitInputs c (root.inputFit input)
  have hread := reads input.shape literals j
  rw [input.circuitInputs_toList c (root.inputFit input)] at hread
  have he := root.evaluates input i false bit
  change c.eval literals j = _ at he
  rw [he] at hread
  have hpair : ((input.neffRealNumerators i).1, (0 : ℤ)) = input.neffRealNumerators i :=
    Prod.ext rfl (himag i).symm
  rw [hpair]
  refine ⟨?_, hread.2⟩
  intro cfg hrun
  exact decisionWindow_mono (hread.1 cfg hrun) (readoutScale_composition
    (readoutWorkspaceScale c input.shape) input.parameterSize constant root.coefficient root.power
      spacePower (root.cost input))

private theorem layerWorkspace_bound {family : List Bool → LayerSchedule}
    (h : LayerDirectory family) (hdepth : UnaryFn (fun x => (family x).depth)) :
    ∃ coefficient power : ℕ, 0 < coefficient ∧
      ∀ input : RootApproximationData,
        readoutWorkspaceScale (family input.shape).circuit input.shape ≤ coefficient *
          input.parameterSize ^ power := by
  obtain ⟨p, hp⟩ := unaryFn_polynomial_bound (h.workspace_unary hdepth)
  obtain ⟨coefficient, power, positive, bound⟩ := registerPolynomial_bound p 4
  refine ⟨coefficient, power, positive, fun input => ?_⟩
  have hpos : 1 ≤ input.parameterSize := by
    unfold RootApproximationData.parameterSize
    omega
  exact (hp input.shape).trans (bound input.parameterSize hpos input.shape.length
    input.shape_length_le)

private theorem circuitInputs_packed (data : RootApproximationData) (c : ParallelBitCircuit)
    (hlen : c.literalCount = data.literals.length) :
    data.circuitInputs c hlen =
      fun i => data.packedCoefficientBits (i.cast (hlen.trans data.literals_length)) := by
  apply List.ofFn_injective
  exact (data.circuitInputs_toList c hlen).trans (data.packedCoefficientBits_toList.symm.trans
    (List.ofFn_congr (hlen.trans data.literals_length).symm data.packedCoefficientBits))

private theorem contents_transport {A B : LayerSchedule} (e : A = B) {n : ℕ}
    (hA : A.literalCount = n) (hB : B.literalCount = n) (bits : Fin n → Bool) (k : ℕ) :
    A.contents (fun i => bits (i.cast hA)) A.depth k =
      B.contents (fun i => bits (i.cast hB)) B.depth k := by
  subst e
  rfl

private theorem routeNormalizedRead (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    {q cap bits workspace clock : ℕ} {p : Polynomial ℤ}
    (read : ∀ i : Fin (2 ^ q * 2 ^ q), S.contents input S.depth i.val =
      polynomialPrefixBits (p.map (Int.castRingHom (Word q))) i)
    (hp : p ≠ 0) (hPos : 0 < p.natDegree) (hDegCap : p.natDegree ≤ cap)
    (hCoeff : ∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ bits)
    (hCapacity : integerMultiplicityCapacity (neffRootMatrixSize cap) cap bits < 2 ^ q)
    (hResources : ∀ i : Fin (2 ^ q),
      let A := neffMaskedLayerArm (neffNormalizedRawMask q).width (neffNormalizedCoordinatePayload
        q)
        (neffNormalizedCoordinateArm q i.val (neffNormalizedProjectionWorker q cap bits i.val))
          (.copy i.val)
      A.width ≤ workspace ∧ A.depth ≤ clock) :
    let T := S.routeInto (neffNormalizedProjectionSchedule q cap bits workspace clock)
      AddressedGate.copy
    NeffNormalizedCoordinateReads p q (T.contents input T.depth) := by
  intro T
  let N := neffNormalizedProjectionSchedule q cap bits workspace clock
  have hCount : N.literalCount = 2 ^ q * 2 ^ q := neffProjectionNorm_literals _ _ _ _ _
  have hIn : (fun i : Fin N.literalCount => (AddressedGate.copy i.val).eval
      (S.contents input S.depth)) =
      fun i => polynomialPrefixBits (p.map (Int.castRingHom (Word q))) (i.cast hCount) :=
    funext fun i => read (i.cast hCount)
  have hRoute := LayerSchedule.routeInto_contents S N AddressedGate.copy input
  rw [hIn] at hRoute
  change NeffNormalizedCoordinateReads p q ((S.routeInto N AddressedGate.copy).contents input _)
  rw [hRoute]
  exact neffNormalizedProjectionSchedule_reads hp hPos hDegCap hCoeff hCapacity hResources

private theorem normalizedFrame_reads (data : RootApproximationData) {q W T : ℕ}
    (hCq : data.coefficientBits ≤ 2 ^ q)
    (hMult : integerMultiplicityCapacity (neffRootMatrixSize data.degree) data.degree
      data.coefficientBits < 2 ^ q)
    (hRes : ∀ i : Fin (2 ^ q),
      let A := neffMaskedLayerArm (neffNormalizedRawMask q).width
        (neffNormalizedCoordinatePayload q)
        (neffNormalizedCoordinateArm q i.val (neffNormalizedProjectionWorker q data.degree
          data.coefficientBits i.val)) (.copy i.val)
      A.width ≤ W ∧ A.depth ≤ T)
    (hPos : 0 < data.degree) :
    let A := neffRealNormalizedFrame q data.degree data.coefficientBits W T
    NeffNormalizedCoordinateReads data.integralPolynomial q
      (A.contents data.packedCoefficientBits A.depth) := by
  intro A
  have hPd := data.integralPolynomial_natDegree
  exact routeNormalizedRead (neffDensePrefixSchedule q data.degree data.coefficientBits)
    data.packedCoefficientBits (neffDensePrefixSchedule_read data q hCq)
    data.integralPolynomial_ne_zero (hPd ▸ hPos) hPd.le data.integralPolynomial_height hMult hRes


/-- The circuit for the shape of an input, with the shape's parameters read off. -/
private theorem realRootStages_eq (wordExponent : List Bool → ℕ)
    (family : List Bool → LayerSchedule) (constant power : ℕ) (workspace clock : List Bool → ℕ)
    (data : RootApproximationData) :
    neffRealRootStages wordExponent family constant power workspace clock data.shape =
      neffRealRootSchedule wordExponent family constant power
        (neffRealWordExponent constant power data.shape) data.degree data.coefficientBits
        data.precision (neffRealRoundingWidth constant power data.shape) (workspace data.shape)
        (clock data.shape) := by
  unfold neffRealRootStages
  rw [neffShapeDegree_code, neffShapeCoefficientBits_code, neffShapePrecision_code]

/-- A certified real split family gives the uniform circuit for the rounded real-root list. -/
theorem neffRealRootCircuit_of_realSplit (hSplit : NeffRealSplitSchedule) :
    Nonempty NeffRealRootCircuit := by
  obtain ⟨expo, family, constant, power, hExpo, hFamily, _, hSpec, hVerify⟩ :=
    neffProjectionBoundedDispatch_verified hSplit
  obtain ⟨workspace, clock, hW, hT, hBound⟩ := neffNormalizedProjectionSchedule_budget
    (neffRealWordExponent_unary constant power) neffShapeDegree_directory
    neffShapeCoefficientBits_directory
  let S := neffRealRootStages expo family constant power workspace clock
  have hDir : LayerDirectory S :=
    neffRealRootStages_directory hExpo hFamily constant power hW hT
  have hDepth : UnaryFn (fun x => (S x).depth) :=
    neffRealRootStages_depth_unary hSpec hT (fun x => (hBound x 0).2)
  obtain ⟨coefficient, power', positive, cost⟩ := layerWorkspace_bound hDir hDepth
  have inputFit (data : RootApproximationData) :
      (S data.shape).literalCount = data.literals.length := by
    rw [data.literals_length]
    change (neffShapeDegree data.shape + 1) * (neffShapeCoefficientBits data.shape + 1) = _
    simp only [neffShapeDegree_code, neffShapeCoefficientBits_code]
  have outputFit (data : RootApproximationData) :
      (S data.shape).resultCount = data.resultBits := by
    change 2 * neffShapeDegree data.shape *
      (neffShapeCoefficientBits data.shape + neffShapePrecision data.shape + 5 + 1) = _
    simp only [neffShapeDegree_code, neffShapeCoefficientBits_code, neffShapePrecision_code,
      RootApproximationData.resultBits, RootApproximationData.numeratorBits]
  refine ⟨⟨S, hDir, coefficient, power', positive, inputFit, outputFit, cost, ?_⟩⟩
  intro data i imag bit
  -- the parameters of the circuit for this input
  let d := data.degree
  let c := data.coefficientBits
  let p := data.precision
  let q := neffRealWordExponent constant power data.shape
  let b := neffProjectionUniformSplitBound constant power d c (p + 1)
  let w := 2 ^ b + p + 2
  have hb : neffRealSplitBound constant power data.shape = b := by
    simp only [neffRealSplitBound, neffShapeDegree_code, neffShapeCoefficientBits_code,
      neffShapePrecision_code, b, d, c, p]
  have hw : neffRealRoundingWidth constant power data.shape = w := by
    simp only [neffRealRoundingWidth, hb, neffShapePrecision_code, w, p]
  obtain ⟨hbq, hDiv, hMult, hNumBits, hCq, hDq⟩ := neffRealWordExponent_spec constant power
    data.shape
  simp only [hb, hw, neffShapeDegree_code, neffShapeCoefficientBits_code,
    neffShapePrecision_code] at hbq hDiv hMult hNumBits hCq hDq
  let W := workspace data.shape
  let T := clock data.shape
  let R := neffRealRootSchedule expo family constant power q d c p w W T
  have hSR : S data.shape = R := by
    have h := realRootStages_eq expo family constant power workspace clock data
    rw [hw] at h
    dsimp only [S, R, q, d, c, p, w, b, W, T] at h ⊢
    exact h
  rw [LayerSchedule.eval_eq_contents, circuitInputs_packed]
  have hRlit : R.literalCount = (d + 1) * (c + 1) := by
    rw [← hSR]
    exact (inputFit data).trans data.literals_length
  rw [contents_transport hSR _ hRlit]
  change R.contents data.packedCoefficientBits R.depth (data.bitIndex i imag bit) = _
  -- the polynomial
  let P := data.integralPolynomial
  have hP : P ≠ 0 := data.integralPolynomial_ne_zero
  have hPd : P.natDegree = d := data.integralPolynomial_natDegree
  have hPos : 0 < P.natDegree := by rw [hPd]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hHeight := data.integralPolynomial_height
  -- the dense coefficients feed the normalization
  let A := neffRealNormalizedFrame q d c W T
  have hRes := hBound data.shape
  simp only [neffShapeDegree_code, neffShapeCoefficientBits_code] at hRes
  have hAreads : NeffNormalizedCoordinateReads P q (A.contents data.packedCoefficientBits
      A.depth) := by
    dsimp only [A, P, q, d, c, W, T]
    exact normalizedFrame_reads data hCq hMult hRes (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  -- the selected split
  let ports := neffNormalizedCoordinatePorts q
  let Dsp := neffProjectionBoundedDispatch (bitSource A.width) expo family constant power q d c
    (p + 1) A.width.size ports
  let args : Fin (bitSource A.width).literalCount → Bool :=
    fun j => A.contents data.packedCoefficientBits A.depth j.val
  have hCopy : (bitSource A.width).contents args 0 = A.contents data.packedCoefficientBits A.depth :=
    neffProjectionDispatch_sourceContents A data.packedCoefficientBits
  have hn : (neffProjectionFactor P).natDegree ≤ d := hPd ▸ neffNormalizedFactor_degree_le hP
  let s := neffProjectionArmShape P.natDegree (neffProjectionFactor P).natDegree c (p + 1)
  let q₀ := expo s.encode
  have hQ₀b : q₀ ≤ b := (neffProjectionUniformSplitBound_spec hSpec c (p + 1) hPd.le hn).1
  have hQ₀ : q₀ ≤ q := hQ₀b.trans hbq
  let widen : Fin (2 ^ q₀) → Fin (2 ^ q) := fun j =>
    j.castLE (Nat.pow_le_pow_right (by decide) hQ₀)
  have hObs : NeffProjectionObservedDegrees q ports ((bitSource A.width).contents args 0)
      P.natDegree (neffProjectionFactor P).natDegree := by
    rw [hCopy]
    exact hAreads.degree
  have hNum (k bit : Fin (2 ^ q₀)) : (bitSource A.width).contents args 0
      (ports.numerator + (k.val * ports.stride + bit.val)) =
        modularBit ((neffProjectionSplitNumerator P).coeff k.val : Word q₀) bit := by
    rw [hCopy]
    have h := hAreads.numerator (polynomialPrefixAddress (widen k) (widen bit))
    rw [polynomialPrefixBits_at, coeff_map, Int.coe_castRingHom] at h
    simpa only [ports, neffNormalizedCoordinatePorts, polynomialPrefixAddress, widen,
      Fin.val_castLE, modularBit_intCast, Nat.zero_add] using h
  have hDen (bit : Fin (2 ^ q₀)) : (bitSource A.width).contents args 0
      (ports.denominator + bit.val) = modularBit (P.leadingCoeff.natAbs : Word q₀) bit := by
    rw [hCopy]
    have h := hAreads.denominator (widen bit)
    simpa only [ports, neffNormalizedCoordinatePorts, widen, Fin.val_castLE, modularBit_natCast]
      using h
  have hCapD : d < 2 ^ (2 ^ q) := hDq.trans (Nat.lt_two_pow_self)
  have hSrc : (bitSource A.width).width ≤ 2 ^ A.width.size := (Nat.lt_size_self _).le
  have hReads := hVerify (bitSource A.width) q d c (p + 1) A.width.size ports P hP hHeight args
    hCapD hPd.le hn hSrc hbq hObs hNum hDen
  obtain ⟨values, hValues, _, _, hFits, _, hRows⟩ := hReads
  -- the dispatch frame holds the split output
  let B := neffRealDispatchFrame expo family constant power q d c p W T
  have hB : B.contents data.packedCoefficientBits B.depth = Dsp.contents args Dsp.depth := by
    have h := LayerSchedule.routeInto_contents A Dsp AddressedGate.copy data.packedCoefficientBits
    dsimp only [B, A, Dsp, args, ports, q, d, c, p, W, T, AddressedGate.eval,
      neffRealDispatchFrame] at h ⊢
    exact h
  have hRowsB (row : Fin d) (k : Fin (neffRealSplitRecordWidth q)) :
      B.contents data.packedCoefficientBits B.depth
        (2 ^ q + (row.val * neffRealSplitRecordWidth q + k.val)) =
        neffRealSplitRecordBit values[row.val]? k := by
    rw [hB]
    exact hRows row k
  -- every slot holds a fraction record after filling
  let F := neffRealFill B q d
  let roots : Fin d → GaussianFraction := fun j => values.getD j.val neffRealFillZero
  have hFrac (j : Fin d) (part : Fin 3) (k : Fin (2 ^ q)) :
      F.contents data.packedCoefficientBits F.depth
        (2 ^ q + 1 + j.val * neffRealSplitRecordWidth q + (part.val * 2 ^ q + k.val)) =
        gaussianFractionRecordBits (roots j) ⟨part.val * 2 ^ q + k.val, block_address_lt part k⟩ :=
    neffRealFill_read B data.packedCoefficientBits values hRowsB j part k
  have hFit (j : Fin d) : (roots j).Fits (2 ^ b) := by
    have hexp : 2 ^ q₀ - 1 ≤ 2 ^ b :=
      (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hQ₀b)
    by_cases hj : j.val < values.length
    · have hm : values[j.val] ∈ values := List.getElem_mem hj
      obtain ⟨him, _, hreal, hden⟩ := hFits _ hm
      change (values.getD j.val neffRealFillZero).Fits (2 ^ b)
      rw [List.getD_eq_getElem _ _ hj]
      refine ⟨?_, ?_⟩
      · rw [him, Int.natAbs_zero, Nat.add_zero]
        exact hreal.le.trans (Nat.pow_le_pow_right (by decide) hexp)
      · exact hden.le.trans (Nat.pow_le_pow_right (by decide) hexp)
    · change (values.getD j.val neffRealFillZero).Fits (2 ^ b)
      rw [List.getD_eq_default values neffRealFillZero (show values.length ≤ j.val by omega)]
      exact ⟨by simp [neffRealFillZero, GaussianFraction.ofInt], by
        simpa [neffRealFillZero, GaussianFraction.ofInt] using Nat.one_le_two_pow⟩
  -- the rounding bank
  have hwdef : w = 2 ^ b + p + 2 := rfl
  have hBudget : 2 ^ b + (p + 2) ≤ w := by omega
  have hwq : w + 1 < 2 ^ q := by
    have h : fixedScaleDivisionCapacity (w + 1) w < 2 ^ q := hDiv
    unfold fixedScaleDivisionCapacity at h
    omega
  have hpw : p + 2 ≤ w := (Nat.le_add_left _ _).trans hBudget
  have hd (j : Fin d) : (roots j).denominator ≤ 2 ^ w :=
    (hFit j).2.trans (Nat.pow_le_pow_right (by decide) ((Nat.le_add_right _ _).trans hBudget))
  have hnum (j : Fin d) (coordinate : Bool) :
      |(rootFractionNumerator (roots j) coordinate : ℝ)| ≤ 2 ^ (w - (p + 2)) := by
    have h := GaussianFraction.rootFractionNumerator_natAbs_le (hFit j) coordinate
    have hin : |rootFractionNumerator (roots j) coordinate| ≤ (2 : ℤ) ^ (2 ^ b) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h
    have hreal : |(rootFractionNumerator (roots j) coordinate : ℝ)| ≤ (2 : ℝ) ^ (2 ^ b) := by
      exact_mod_cast hin
    exact hreal.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_sub_of_add_le hBudget))
  have hf (j : Fin d) (coordinate : Bool) :
      signedWordFits (2 ^ q) ((roots j).value.dyadicNumerators p |>.coordinate coordinate) :=
    GaussianFraction.dyadicNumerators_signedFit (hFit j) hBudget hwq coordinate
  have hbits : c + p + 5 ≤ 2 ^ q := hNumBits
  have hOut := neffRoundingBank_bit hDiv hpw hbits F
    data.packedCoefficientBits roots hFrac hd hnum hf i imag bit
  change R.contents data.packedCoefficientBits R.depth
    ((dyadicCoordinateRow i imag).val * (c + p + 5 + 1) + bit.val) = _
  rw [hOut]
  -- the rounded slot is the padded real-root list entry
  have hval : (roots i).value = (⟨data.neffRealRationalList.getD i.val 0, 0⟩ : GaussianRational) := by
    have hL : data.neffRealRationalList = values.map (fun u => u.value.re) := hValues.symm
    change (values.getD i.val neffRealFillZero).value = _
    by_cases h : i.val < values.length
    · have hm : values[i.val] ∈ values := List.getElem_mem h
      obtain ⟨him, _, _, _⟩ := hFits _ hm
      have hl : i.val < (values.map fun u => u.value.re).length := by
        rw [List.length_map]
        exact h
      rw [List.getD_eq_getElem _ _ h, hL, List.getD_eq_getElem _ _ hl, List.getElem_map]
      apply QuadraticAlgebra.ext
      · rfl
      · simp [GaussianFraction.value, him]
    · have hl : (values.map fun u => u.value.re).length ≤ i.val := by
        rw [List.length_map]
        omega
      rw [List.getD_eq_default values neffRealFillZero (show values.length ≤ i.val by omega), hL, List.getD_eq_default _ _ hl]
      simp [neffRealFillZero]
  rw [hval]
  rfl

/-- Neff's uniform circuit for the rounded real-root list. -/
theorem neffUniformRealRootCircuit : Nonempty NeffRealRootCircuit :=
  neffRealRootCircuit_of_realSplit neffRealSplitSchedule

/-- The same uniform circuit approximates each distinct real root once, within the requested
error. Its depth and binary gate-count length are polynomial in the compact input parameters. -/
theorem neffUniformRealRootApproximation :
    ∃ root : NeffRealRootCircuit, ∀ input : RootApproximationData,
      let c := root.family input.shape
      max c.depth ((c.depth + 1) * c.width).size ≤
        root.coefficient * input.parameterSize ^ root.power ∧
      input.realRootCount ≤ input.degree ∧
      ∃ roots : Fin input.degree → ℝ,
        (∀ i j, i.val < input.realRootCount → j.val < input.realRootCount →
          roots i = roots j → i = j) ∧
        (∀ x : ℝ, input.polynomial.IsRoot (x : ℂ) ↔
          ∃ i, i.val < input.realRootCount ∧ roots i = x) ∧
        ∀ i, i.val < input.realRootCount →
          |((input.neffRealNumerators i).1 : ℝ) / 2 ^ (input.precision + 2) - roots i| ≤
            1 / 2 ^ input.precision := by
  obtain ⟨root⟩ := neffUniformRealRootCircuit
  exact ⟨root, fun input => ⟨root.resources input, input.neffRealNumerators_spec.1,
    input.neffRealNumerators_spec.2.1⟩⟩

/-- Neff's real-root approximation with an indexed machine for its output bits. -/
theorem neffIndexedRealRootApproximation : NeffIndexedRealRootApproximation := by
  obtain ⟨root⟩ := neffUniformRealRootCircuit
  exact root.indexed

end RelativizedClasses
