import SchubertSandwich.Paper.ConditionalBox.ChartNormals
import SchubertSandwich.Paper.ConditionalTargetChartLift
import SchubertSandwich.CompactIncidence.SourceAngleSeams

/-! # Exact admissible normals at exceptional polar parameters -/

noncomputable section

namespace Sandwich

open ConditionalCounting CompactIncidence Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

private theorem euclideanLiftDerivative_vector {d : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ}
    {y : Fin d → ℝ} (hF : DifferentiableAt ℝ F y) (z : Fin d → ℝ) :
    euclideanLiftDerivative F y (WithLp.toLp 2 z) = WithLp.toLp 2 (fderiv ℝ F y z) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hD : euclideanLiftDerivative F y =
      L.symm.toContinuousLinearMap.comp ((fderiv ℝ F y).comp L.toContinuousLinearMap) :=
    (L.symm.toContinuousLinearMap.hasFDerivAt.comp _ (hF.hasFDerivAt.comp
      (WithLp.toLp 2 y) L.toContinuousLinearMap.hasFDerivAt)).fderiv
  rw [hD]
  rfl

private theorem chartAtPolarPoint {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (ω : PolarParameterSpace (schubertWords u v w))
    (face : Option ({i : Fin d[n] // i.val < n * (n - 1)} × Bool))
    (hface : ∀ f ∈ face, schubertPolarLift u v w bal ω f.1.val = if f.2 then 1 else 0) :
    ∃ c : TargetChart n, ∃ x ∈ c.domain, c.face = face ∧
      c.map u v w bal x = evIm u v w ω ∧
      (∀ z : c.Free → ℝ,
        WithLp.toLp 2 (fderiv ℝ (c.map u v w bal) x z) =
          evImPolarDerivative u v w bal ω (WithLp.toLp 2 (fderiv ℝ c.lift x z))) ∧
      ∃ m : Fin d[n] → ℤ, (∀ i : Fin d[n], i.val < n * (n - 1) → m i = 0) ∧
        c.lift x = schubertPolarLift u v w bal ω + fun i => (m i : ℝ) := by
  let y := schubertPolarLift u v w bal ω
  have hy : y ∈ Set.Icc 0 1 := schubertPolarLift_mem_Icc u v w bal ω
  obtain ⟨c, x, m, hC, hx, hr, hshift⟩ := targetChart_representative y hy face hface
  let F := schubertCoords u v w bal
  have hr' (i : Fin (schubertWords u v w).size) :
      m (finCongr (schubertWords_dimension u v w bal)
        (sourceIndexEquiv (schubertWords u v w) (.inl i))) = 0 :=
    hr _ ((schubertSource_radial_iff u v w bal _).mp ⟨i, rfl⟩)
  refine ⟨c, x, hx, hC, ?_, ?_, m, hr, hshift⟩
  · change F (c.lift x) = _
    rw [hshift]
    have hperiod := congrArg targetCoords (schubertIncidence_add_integer_angles u v w bal y m hr')
    change F (y + fun i => (m i : ℝ)) = F y at hperiod
    rw [hperiod]
    change schubertCoords u v w bal y = _
    rw [← evIm_wrap u v w bal y hy, wrapSchubertSource_schubertPolarLift]
  · intro z
    rw [TargetChart.map_derivative]
    have hregular := (contDiff_schubertCoords 1 u v w bal).differentiable (by norm_num)
    rw [← euclideanLiftDerivative_vector (hregular (c.lift x)), hshift,
      schubertDerivative_add_integer_angles u v w bal y m hr']
    rfl

private theorem singleFace {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (ω : PolarParameterSpace (schubertWords u v w))
    (hω : ω ∉ polarParameterInterior (schubertWords u v w)) :
    ∃ f : {i : Fin d[n] // i.val < n * (n - 1)} × Bool,
      schubertPolarLift u v w bal ω f.1.val = if f.2 then 1 else 0 := by
  let y := schubertPolarLift u v w bal ω
  have hy := schubertPolarLift_mem_Icc u v w bal ω
  have hboundary : y ∈ conditionalRadialBoundary n :=
    (wrapSchubertSource_mem_boundary u v w bal hy).mp (by
      rw [wrapSchubertSource_schubertPolarLift]
      exact hω)
  obtain ⟨_, i, hi, he⟩ := hboundary
  rcases he with h0 | h1
  · exact ⟨⟨⟨i, hi⟩, false⟩, h0⟩
  · exact ⟨⟨⟨i, hi⟩, true⟩, h1⟩

private theorem admissibleNormal_of_full {n : ℕ} {c : TargetChart n} [DecidableEq c.Free]
    {f : (c.Free → ℝ) → Fin d[n] → ℝ} {x : c.Free → ℝ} {τ : ℝ} {η : Fin d[n] → ℝ}
    (hc : c.face = none) (hη : ‖η‖ = 1)
    (hrow : ∀ j, |chartNormalEntry f x η j| ≤ Real.sqrt (↑(d[n] : ℕ) : ℝ) * τ) :
    c.AdmissibleNormal f x τ η := by
  rcases c with ⟨negative, face⟩
  change face = none at hc
  subst face
  exact ⟨hη, hrow⟩

private theorem admissibleNormal_of_face {n : ℕ} {c : TargetChart n} [DecidableEq c.Free]
    {f : (c.Free → ℝ) → Fin d[n] → ℝ} {x : c.Free → ℝ} {τ : ℝ} {η : Fin d[n] → ℝ}
    {face} (hc : c.face = some face) (hη : ‖η‖ = 1)
    (hrow : ∀ j, chartNormalEntry f x η j = 0) :
    c.AdmissibleNormal f x τ η := by
  rcases c with ⟨negative, chartFace⟩
  change chartFace = some face at hc
  subst chartFace
  exact ⟨hη, hrow⟩

/-- An exceptional polar parameter admits a sign chart and a unit infinity
normal, with an exact left kernel on the boundary and the square-root
dimension estimate in the interior. -/
theorem targetChartOfPolarExceptional {n : ℕ} (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (ω : PolarParameterSpace (schubertWords u v w))
    {τ : ℝ} (hω : ω ∉ polarParameterInterior (schubertWords u v w) ∨
      NearSingular (evImPolarDerivative u v w bal ω) τ) :
    ∃ c : TargetChart n, ∃ x ∈ c.domain,
      c.map u v w bal x = evIm u v w ω ∧
      (c.face = none ↔ ω ∈ polarParameterInterior (schubertWords u v w)) ∧
      (∃ m : Fin d[n] → ℤ, (∀ i : Fin d[n], i.val < n * (n - 1) → m i = 0) ∧
        c.lift x = schubertPolarLift u v w bal ω + fun i => (m i : ℝ)) ∧
      ∃ η, c.AdmissibleNormal (c.map u v w bal) x τ η := by
  classical
  by_cases hi : ω ∈ polarParameterInterior (schubertWords u v w)
  · have hsing := hω.resolve_left (by simpa only [not_not] using hi)
    obtain ⟨c, x, hx, hC, hF, hD, hlift⟩ := chartAtPolarPoint u v w bal ω none (by simp)
    refine ⟨c, x, hx, hF, ⟨fun _ => hi, fun _ => hC⟩, hlift, ?_⟩
    let A := evImPolarDerivative u v w bal ω
    let col (j : c.Free) := WithLp.toLp 2 (fderiv ℝ c.lift x (Pi.single j 1))
    have hd : 0 < d[n] := by positivity
    obtain ⟨η, hη, hrow⟩ :=
      targetChart_leftNormal_sqrt hd A hsing col (fun j => c.liftColumn_norm x j)
    refine ⟨η, admissibleNormal_of_full hC hη ?_⟩
    intro j
    have he : fderiv ℝ (c.map u v w bal) x (Pi.single j 1) = WithLp.ofLp (A (col j)) :=
      congrArg WithLp.ofLp (hD (Pi.single j 1))
    unfold chartNormalEntry
    rw [he]
    exact hrow j
  · obtain ⟨face, hf⟩ := singleFace u v w bal ω hi
    obtain ⟨c, x, hx, hC, hF, _, hlift⟩ := chartAtPolarPoint u v w bal ω (some face) (by
      intro f hf'
      cases Option.mem_some_iff.mp hf'
      exact hf)
    have hnot : c.face ≠ none := by simp [hC]
    refine ⟨c, x, hx, hF, ⟨fun h => (hnot h).elim, fun h => (hi h).elim⟩, hlift, ?_⟩
    let D := PiLp.continuousLinearEquiv 2 ℝ (fun _ : c.Free => ℝ)
    let B := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d[n] => ℝ)
    let T := B.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (c.map u v w bal) x).comp D.toContinuousLinearMap)
    have hdim : Fintype.card c.Free < d[n] := c.freeCard_lt (face := face) (by simp [hC])
    obtain ⟨η, hn, hm, hz⟩ := targetChart_faceNormal hdim T
      (fun j => WithLp.toLp 2 (Pi.single j 1))
    refine ⟨η, admissibleNormal_of_face hC ((targetNormal_norm_eq_one_iff η).2 ⟨hn, hm⟩) ?_⟩
    intro j
    exact hz j

/-- Nearness to an exceptional value supplies an admissible normal on a full
sign chart or one of its radial faces. -/
theorem targetChartAdmissibleNormal_spec {n : ℕ} (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) {τ : ℝ} {t : Fin d[n] → ℝ}
    (_hτ : 0 < τ) (hnear : NearPolarExceptional u v w bal τ t) :
    ∃ c : TargetChart n, ∃ x ∈ c.domain, ‖c.map u v w bal x - t‖ ≤ τ ∧
      ∃ η, c.AdmissibleNormal (c.map u v w bal) x τ η := by
  obtain ⟨y, hy, hclose⟩ := hnear
  rw [polarExceptionalValues_spec] at hy
  obtain ⟨ω, he, hω⟩ := hy
  obtain ⟨c, x, hx, hval, _, _, hη⟩ := targetChartOfPolarExceptional hn u v w bal ω hω
  exact ⟨c, x, hx, by rwa [hval, he], hη⟩

end Sandwich
