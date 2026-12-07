import SchubertSandwich.Paper.ConditionalRegularPersistenceLifts
import SchubertSandwich.CompactIncidence.RealEvaluationFibers
import SchubertSandwich.ConditionalCounting.ContractionFamilies
import SchubertSandwich.ConditionalCounting.FiberContinuation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Persistence of the exact count at regular targets -/

noncomputable section

namespace Sandwich

open Set Filter Metric MeasureTheory CompactIncidence ConditionalCounting Encodings
  SchubertIntersections
open scoped Topology ComplexOrder

attribute [local irreducible] inputDimension inputPermutation

variable (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)

local notation "n" => inputDimension z
local notation "d" => coordinateDimension n
local notation "X" => (Fin d → ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "u" => inputPermutation 0 z hz
local notation "v" => inputPermutation 1 z hz
local notation "w" => inputPermutation 2 z hz
local notation "bal" => Iff.mp (inputIsBalanced_iff z hz) hb
local notation "W" => schubertWords u v w
local notation "Ω" => PolarParameterSpace W
local notation "R" => schubertSourceReindex u v w bal
local notation "F" => schubertEuclideanCoords u v w bal

private theorem evIm_localRoot (ω : Ω) (hi : ω ∈ polarParameterInterior W) {τ : ℝ}
    (hτ : 0 < τ) (hreg : ¬ NearSingular (evImPolarDerivative u v w bal ω) τ)
    (N : Set Ω) (hN : N ∈ 𝓝 ω) :
    ∃ U : Set Ω, IsOpen U ∧ ω ∈ U ∧ U ⊆ N ∧
      ∀ᶠ t' in 𝓝 (evIm u v w ω), ∃! ω', ω' ∈ U ∧ evIm u v w ω' = t' := by
  let x := schubertPolarLift u v w bal ω
  let a : E := WithLp.toLp 2 x
  let χ := conditionalPolarChart z hz hb a
  have hχa : χ a = ω :=
    (conditionalPolarChart_closed z hz hb a (schubertPolarLift_mem_Icc u v w bal ω)).trans
      (wrapSchubertSource_schubertPolarLift u v w bal ω)
  have haχ : a ∈ χ.source := conditionalPolarChart_mem_source z hz hb fun i => by
    change (R (schubertPolarLift u v w bal ω)) (sourceIndexEquiv W (.inl i)) ∈ _
    rw [schubertPolarLift, LinearIsometryEquiv.apply_symm_apply, normalizedPolarLift,
      Equiv.symm_apply_apply]
    exact hi i
  obtain ⟨L, hL, _⟩ := exists_equiv_of_not_nearSingular hτ hreg
  have hspec : HasFDerivAt F (L : E →L[ℝ] E) a := by
    rw [hL]
    have hd := (contDiff_schubertEuclideanCoords 1 u v w bal).differentiable (by norm_num)
    exact (hd a).hasFDerivAt
  have hstrict : HasStrictFDerivAt F (L : E →L[ℝ] E) a :=
    (contDiff_schubertEuclideanCoords 1 u v w bal).contDiffAt.hasStrictFDerivAt'
      hspec (by norm_num)
  let J := hstrict.toOpenPartialHomeomorph F
  have haJ : a ∈ J.source := hstrict.mem_toOpenPartialHomeomorph_source
  let S := (χ.source ∩ J.source) ∩ interior (χ ⁻¹' N)
  have hS : IsOpen S := (χ.open_source.inter J.open_source).inter isOpen_interior
  have hpreN : χ ⁻¹' N ∈ 𝓝 a := by
    have hnχ : N ∈ 𝓝 (χ a) := hχa.symm ▸ hN
    exact χ.continuousAt haχ hnχ
  have haS : a ∈ S := ⟨⟨haχ, haJ⟩, mem_interior_iff_mem_nhds.mpr hpreN⟩
  have heval (y : E) (hy : y ∈ S) :
      WithLp.toLp 2 (evIm u v w (χ y)) = J y := by
    rw [show (J : E → E) = F from hstrict.toOpenPartialHomeomorph_coe]
    exact evIm_conditionalPolarChart z hz hb a hy.1.1
  have hJopen := J.isOpen_image_of_subset_source hS (fun _ hy => hy.1.2)
  have hvalJ : WithLp.toLp 2 (evIm u v w ω) ∈ J '' S :=
    ⟨a, haS, (heval a haS).symm.trans (congrArg (fun x : Ω => WithLp.toLp 2 (evIm u v w x)) hχa)⟩
  have hJnear : ∀ᶠ t' in 𝓝 (evIm u v w ω), WithLp.toLp 2 t' ∈ J '' S :=
    (hJopen.preimage (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))).mem_nhds hvalJ
  refine ⟨χ '' S, χ.isOpen_image_of_subset_source hS (fun _ hy => hy.1.1),
    ⟨a, haS, hχa⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (interior_subset hy.2 : y ∈ χ ⁻¹' N)
  · filter_upwards [hJnear] with t' ht'
    obtain ⟨y, hy, he⟩ := ht'
    have hyval := (WithLp.toLp_injective 2) ((heval y hy).trans he)
    refine ⟨χ y, ⟨⟨y, hy, rfl⟩, hyval⟩, ?_⟩
    rintro _ ⟨⟨y', hy', rfl⟩, he'⟩
    apply congrArg χ
    apply J.injOn hy'.1.2 hy.1.2
    rw [← heval y' hy', ← heval y hy, he', hyval]

private theorem evIm_marker_ne_half (hn : 0 < n) (ω : Ω) {t : X}
    (ht : t ∈ targetBox n) (h : evIm u v w ω = t) : distISq u v w ω ≠ 1 / 2 := by
  have hmem : WithLp.toLp 2 (evIm u v w ω) ∈ WithLp.toLp 2 '' targetBox n :=
    ⟨t, ht, congrArg (WithLp.toLp 2) h.symm⟩
  have hnear : infDist (WithLp.toLp 2 (evIm u v w ω)) (WithLp.toLp 2 '' targetBox n) ≤
      1 / 100 := by
    rw [infDist_zero_of_mem hmem]
    norm_num
  obtain ⟨hpos, hneg⟩ := evIm_branch_alternatives hn u v w ω hnear
  by_cases hsign : (realHermitian (evSchub u v w ω).1.val).PosDef ∧
      (realHermitian (evSchub u v w ω).2.val).PosDef
  · exact ((hpos hsign).trans (by norm_num : (1 : ℝ) / 200 < 1 / 2)).ne
  · exact ((by norm_num : (1 : ℝ) / 2 < 39 / 10).trans (hneg hsign)).ne'

/-- Lemma 6.2 gives the exact number of positive preimages at each separated target in the box. -/
theorem evIm_regularFiber_count (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {t : X} (ht : t ∈ targetBox n) (havoid : ¬ NearPolarExceptional u v w bal τ t) :
    (evImDistanceFiber u v w t).Finite ∧
      Nat.card (evImDistanceFiber u v w t) = schubertCoefficient u v w := by
  let D := targetBox n ∩ Metric.ball t τ
  let p : D := ⟨t, ht, mem_ball_self hτ⟩
  have hD : IsOpen D := (isOpen_targetBox n).inter isOpen_ball
  let G : D × Ω → X := fun q => evIm u v w q.2
  have hlocal : IsLocallyConstant fun q : D => (evImDistanceFiber u v w q.val).encard := by
    apply isLocallyConstant_selectedFiberCard (G := G) (t := Subtype.val)
      ((continuous_evIm u v w bal).comp continuous_snd) continuous_subtype_val
      (continuous_distISq u v w bal) (1 / 2 : ℝ)
    · intro q ω hω
      exact evIm_marker_ne_half z hz (by omega) ω q.prop.1 hω
    · intro q ω hω N hN
      have hclose : ‖evIm u v w ω - t‖ ≤ τ := by
        change evIm u v w ω = q.val at hω
        rw [hω, ← dist_eq_norm]
        exact q.prop.2.le
      obtain ⟨hi, hreg⟩ := polarSource_regular_of_close u v w bal havoid ω hclose
      obtain ⟨U, ho, hu, hsub, huniq⟩ := evIm_localRoot z hz hb ω hi hτ hreg N hN
      refine ⟨U, ho, hu, hsub, ?_⟩
      change evIm u v w ω = q.val at hω
      rw [hω] at huniq
      exact (continuous_subtype_val.continuousAt : ContinuousAt (Subtype.val : D → X) q).eventually
        huniq
  obtain ⟨V, hcount, hV, hp⟩ := _root_.eventually_nhds_iff.mp (hlocal.eventually_eq p)
  let T : Set X := Subtype.val '' V
  have hT : IsOpen T := hD.isOpenMap_subtype_val V hV
  have hTbox : T ⊆ targetBox n := by
    rintro _ ⟨q, _, rfl⟩
    exact q.prop.1
  have hpos : volume T ≠ 0 := hT.measure_ne_zero volume ⟨t, ⟨p, hp, rfl⟩⟩
  have hAE := (ae_mono (Measure.restrict_mono_set volume hTbox)) (evIm_fiber_ae_card hn u v w bal)
  obtain ⟨t', ht', hf, hc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos hAE
  obtain ⟨q, hq, rfl⟩ := ht'
  have he : (evImDistanceFiber u v w t).encard =
      (evImDistanceFiber u v w q.val).encard := (hcount q hq).symm
  exact ⟨(Set.finite_iff_finite_of_encard_eq_encard he).mpr hf, (congrArg ENat.toNat he).trans hc⟩

end Sandwich
