import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! # Flows for the enlarged regular band

The controlling field has bounded speed and is globally Lipschitz. The
Picard–Lindelöf flow therefore exists throughout any specified bounded time
interval. A constraint with derivative zero at every nonpositive value
cannot flow from a nonnegative value into a negative one.
-/

namespace RealAlgebraicSets

open Set Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A vector field of bounded speed which is globally Lipschitz admits a
continuous flow for every bounded set of initial points and times. -/
theorem exists_bounded_time_flow {v : E → E} (hv : Continuous v) (hs : HasCompactSupport v)
    {K : ℝ≥0} (hK : LipschitzWith K v) {r : ℝ≥0} {T : ℝ} (hT : 0 ≤ T) :
    ∃ F : E × ℝ → E, ContinuousOn F (closedBall 0 r ×ˢ Icc (-T) T) ∧
      ∀ x ∈ closedBall (0 : E) r, F (x, 0) = x ∧
        ∀ t ∈ Icc (-T) T, HasDerivWithinAt (fun u => F (x, u)) (v (F (x, t))) (Icc (-T) T) t := by
  obtain ⟨B, hB⟩ := hv.bounded_above_of_compact_support hs
  let L : ℝ≥0 := ⟨max 0 B, le_max_left _ _⟩
  let a : ℝ≥0 := ⟨r + L * T, by positivity⟩
  let t₀ : Icc (-T) T := ⟨0, neg_nonpos.mpr hT, hT⟩
  have hPL : IsPicardLindelof (fun _ => v) t₀ (0 : E) a r L K := by
    refine IsPicardLindelof.of_time_independent (fun x _ => (hB x).trans (le_max_right _ _))
      hK.lipschitzOnWith ?_
    simp [t₀, a]
    change (L : ℝ) * T ≤ ((r : ℝ) + (L : ℝ) * T) - r
    rw [add_sub_cancel_left]
  obtain ⟨F, hF, hcont⟩ := hPL.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  exact ⟨F, hcont, hF⟩

/-- A scalar observable cannot cross from nonnegative to negative if its
derivative is zero whenever it is negative. -/
theorem nonneg_of_hasDerivAt_zero_on_negative {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : 0 ≤ f a)
    (hderiv : ∀ t ∈ Ioo a b, f t < 0 → HasDerivAt f 0 t) : 0 ≤ f b := by
  by_contra hb
  have hb' : f b < 0 := lt_of_not_ge hb
  let Z := (f ⁻¹' {(0 : ℝ)}) ∩ Icc a b
  have hZ : IsCompact Z := by
    exact isCompact_Icc.of_isClosed_subset (by
      simpa [Z, inter_comm] using hf.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := (0 : ℝ)))) inter_subset_right
  have hZnonempty : Z.Nonempty := by
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hab hf ⟨hb'.le, ha⟩
    exact ⟨z, hfz, hz⟩
  obtain ⟨z, hz, hmax⟩ := hZ.exists_isGreatest hZnonempty
  have hzb : z < b := lt_of_le_of_ne hz.2.2 (by rintro rfl; exact hb hz.1.ge)
  have hneg (t : ℝ) (ht : t ∈ Ioo z b) : f t < 0 := by
    by_contra h
    have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc (hz.2.1.trans ht.1.le) le_rfl
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' ht.2.le (hf.mono hsub)
      ⟨hb'.le, le_of_not_gt h⟩
    exact (not_le_of_gt (ht.1.trans_le hu.1)) (hmax ⟨hfu, hsub hu⟩)
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hzb
    (hf.mono (Icc_subset_Icc hz.2.1 le_rfl)) (fun t ht =>
      hderiv t ⟨hz.2.1.trans_lt ht.1, ht.2⟩ (hneg t ht))
  have hnum := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hzb.ne')
  have hz' : f z = 0 := hz.1
  have hfb : f b = 0 := sub_eq_zero.mp hnum |>.trans hz'
  exact hb (by rw [hfb])

/-- The no-crossing statement in the reverse time direction. -/
theorem nonneg_of_reverse_deriv_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hb : 0 ≤ f b)
    (hderiv : ∀ t ∈ Ioo a b, f t < 0 → HasDerivAt f 0 t) : 0 ≤ f a := by
  have hmap : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcont : ContinuousOn (fun t => f (-t)) (Icc (-b) (-a)) :=
    hf.comp continuous_neg.continuousOn hmap
  have hstart : 0 ≤ f (-(-b)) := by simpa using hb
  simpa only [neg_neg] using nonneg_of_hasDerivAt_zero_on_negative (neg_le_neg hab) hcont hstart
    (fun t ht hneg => by
      have ht' : -t ∈ Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa only [Function.comp_def, zero_mul] using
        (hderiv (-t) ht' hneg).comp t (hasDerivAt_neg t))

end RealAlgebraicSets
