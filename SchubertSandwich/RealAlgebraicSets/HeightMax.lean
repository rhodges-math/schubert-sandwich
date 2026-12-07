import SchubertSandwich.RealAlgebraicSets.HeightSystem
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Signed height extrema on compact polynomial sublevels

A short segment which moves strictly upwards while staying in a sublevel
lies in the same connected component as its starting point. At a height
maximum this rules out both strict slack and a nonzero transverse derivative.
-/

namespace RealAlgebraicSets

open Set Filter MvPolynomial PolynomialSystems
open scoped Topology Classical

variable {σ : Type*}

private theorem no_ascending_segment {f : (σ → ℝ) → ℝ} {t : ℝ} {x : σ → ℝ}
    {T : Set (σ → ℝ)} {z : σ → ℝ} (hT : T = {y | f y ≤ t})
    (hx : x ∈ connectedComponentIn T z) (i : σ) (sign : ℝ)
    (hmax : IsMaxOn (fun y : σ → ℝ => sign * y i) (connectedComponentIn T z) x)
    {v : σ → ℝ} (hv : 0 < sign * v i) :
    ¬ (∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), f (x + s • v) ≤ t) := by
  intro h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at h
  obtain ⟨r, hr, hsmall⟩ := h
  let L := fun s : ℝ => x + s • v
  have hseg : L '' Icc 0 (r / 2) ⊆ T := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases h0 : s = 0
    · simpa [L, h0] using connectedComponentIn_subset T z hx
    · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
      have hsball : s ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        linarith [hs.2]
      rw [hT]
      exact hsmall s hsball hspos
  have hl0 : x ∈ L '' Icc 0 (r / 2) := ⟨0, ⟨le_rfl, by positivity⟩, by simp [L]⟩
  have hpc : IsPreconnected (L '' Icc 0 (r / 2)) :=
    isPreconnected_Icc.image L (continuous_const.add
      (continuous_id.smul continuous_const)).continuousOn
  have hin := hpc.subset_connectedComponentIn hl0 hseg
  have hy := hin (show L (r / 2) ∈ L '' Icc 0 (r / 2) by
    exact ⟨r / 2, ⟨by positivity, le_rfl⟩, rfl⟩)
  rw [← connectedComponentIn_eq hx] at hy
  have hbad := hmax hy
  change sign * (x i + r / 2 * v i) ≤ sign * x i at hbad
  nlinarith only [mul_pos (half_pos hr) hv, hbad]

variable [Fintype σ]

private theorem eventually_lt_of_directional_neg {f : (σ → ℝ) → ℝ}
    {x v : σ → ℝ} {A : (σ → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f A x) (hv : A v < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), f (x + s • v) < f x := by
  let L := fun s : ℝ => x + s • v
  have hL : HasDerivAt L v 0 := by
    simpa only [L, one_smul] using
      (hasDerivAt_id' (x := (0 : ℝ))).smul_const v |>.const_add x
  have hd := hf.comp_hasDerivAt_of_eq (0 : ℝ) hL (by simp [L])
  have hslope := hd.tendsto_slope_zero_right (Iio_mem_nhds hv)
  filter_upwards [hslope, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs hspos
  have hneg : s⁻¹ * (f (x + s • v) - f x) < 0 := by
    simpa only [mem_preimage, mem_Iio, Function.comp_apply, zero_add, L, zero_smul,
      add_zero, smul_eq_mul] using hs
  have hinv : 0 < s⁻¹ := inv_pos.mpr hspos
  by_contra! hbad
  exact (not_lt_of_ge (mul_nonneg hinv.le (sub_nonneg.mpr hbad))) hneg

private theorem height_max_conditions {f : (σ → ℝ) → ℝ} {t : ℝ} {i : σ} {x z : σ → ℝ}
    {A : (σ → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f A x)
    (hx : x ∈ connectedComponentIn {y | f y ≤ t} z)
    {sign : ℝ} (hsign : sign ≠ 0)
    (hmax : IsMaxOn (fun y => sign * y i) (connectedComponentIn {y | f y ≤ t} z) x) :
    f x = t ∧ ∀ j ≠ i, A (Pi.single j 1) = 0 := by
  let ei : σ → ℝ := Pi.single i sign
  have hi : 0 < sign * ei i := by simpa [ei, pow_two] using sq_pos_of_ne_zero hsign
  have hle : f x ≤ t :=
    connectedComponentIn_subset {y | f y ≤ t} z hx
  have hlevel : f x = t := by
    refine le_antisymm hle (le_of_not_gt fun hlt => ?_)
    have hL : Continuous (fun s : ℝ => x + s • ei) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hc₀ : ContinuousAt f (x + (0 : ℝ) • ei) := by
      simpa only [zero_smul, add_zero] using hf.continuousAt
    have hc : ContinuousAt (fun s : ℝ => f (x + s • ei)) 0 :=
      hc₀.comp (f := fun s : ℝ => x + s • ei) (hL.continuousAt (x := 0))
    have hevent : ∀ᶠ s in 𝓝 (0 : ℝ), f (x + s • ei) ∈ Iio t :=
      hc (Iio_mem_nhds (by simpa using hlt))
    exact no_ascending_segment rfl hx i sign hmax hi
      ((hevent.filter_mono nhdsWithin_le_nhds).mono fun _ hs => (mem_Iio.mp hs).le)
  refine ⟨hlevel, fun j hji => ?_⟩
  by_contra hne
  let ej : σ → ℝ := Pi.single j 1
  let c := -(A ei + 1) / A ej
  let v := ei + c • ej
  have hv : 0 < sign * v i := by
    simpa [v, ej, Pi.single_eq_of_ne (Ne.symm hji)] using hi
  have hA : A v < 0 := by
    have hval : A v = -1 := by
      simp only [v, map_add, map_smul, smul_eq_mul, c]
      rw [div_mul_cancel₀ _ (show A ej ≠ 0 from hne)]
      ring
    rw [hval]
    norm_num
  have hevent := (eventually_lt_of_directional_neg hf hA).mono
    fun _ hs => hs.le.trans hle
  exact no_ascending_segment rfl hx i sign hmax hv hevent

/-- A signed height extremum on each component satisfies the height equations. -/
theorem heightRoot_in_component (g : MvPolynomial σ ℝ) (i : σ) (a : σ → ℝ)
    (sign : ℝ) (hsign : sign ≠ 0)
    {S : Set (σ → ℝ)} (hS : S = {x | aeval x (g - linearTilt i a) ≤ a i})
    (hcomp : IsCompact S) (z : S) :
    ∃ x : S, x ∈ connectedComponent z ∧
      IsMaxOn (fun y : S => sign * y.val i) (connectedComponent z) x ∧
      ∀ j, aeval x.val (heightSystem g i a j) = 0 := by
  let := isCompact_iff_compactSpace.mp hcomp
  obtain ⟨x, hx, hmax⟩ := isClosed_connectedComponent.isCompact.exists_isMaxOn
    (connectedComponent_nonempty (x := z))
    (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).continuousOn
  refine ⟨x, hx, hmax, ?_⟩
  have hx' : x.val ∈ connectedComponentIn S z.val :=
    connectedComponentIn_eq_image z.property ▸ mem_image_of_mem Subtype.val hx
  have hmax' : IsMaxOn (fun y : σ → ℝ => sign * y i) (connectedComponentIn S z.val) x.val := by
    rw [connectedComponentIn_eq_image z.property]
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  have hxLevel := Eq.mp (congrArg (fun T => x.val ∈ connectedComponentIn T z.val) hS) hx'
  have hmaxLevel := Eq.mp (congrArg (fun T =>
    IsMaxOn (fun y : σ → ℝ => sign * y i) (connectedComponentIn T z.val) x.val) hS) hmax'
  have hd := (aeval_hasStrictFDerivAt (g - linearTilt i a) x.val).hasFDerivAt
  obtain ⟨hlevel, hpartial⟩ := height_max_conditions hd hxLevel hsign hmaxLevel
  intro j
  by_cases hj : j = i
  · subst j
    rw [heightSystem, ite_eq_left rfl, map_sub, aeval_C,
      Algebra.algebraMap_self_apply, hlevel, sub_self]
  · have h := hpartial j hj
    have hid : evalDerivative (g - linearTilt i a) x.val (Pi.single j 1) =
        aeval x.val (pderiv j (g - linearTilt i a)) := by
      rw [evalDerivative_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · simp
    rw [hid, map_sub, pderiv_linearTilt i j a hj] at h
    simpa only [heightSystem, ite_eq_right hj] using h

private theorem evalDerivative_single (g : MvPolynomial σ ℝ) (x : σ → ℝ) (j : σ) :
    evalDerivative g x (Pi.single j 1) = aeval x (pderiv j g) := by
  rw [evalDerivative_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

/-- A regular height system has two distinct simple extrema in every component
of a compact sublevel. Simplicity excludes a component of constant height. -/
theorem heightRoots_two_in_component (g : MvPolynomial σ ℝ) (i : σ) (a : σ → ℝ)
    {S : Set (σ → ℝ)} (hS : S = {x | aeval x (g - linearTilt i a) ≤ a i})
    (hcomp : IsCompact S) (hsimple : ∀ x, (∀ j, aeval x (heightSystem g i a j) = 0) →
      IsSimpleRoot (heightSystem g i a) x) (z : S) :
    ∃ x y : S, x ∈ connectedComponent z ∧ y ∈ connectedComponent z ∧ x ≠ y ∧
      IsSimpleRoot (heightSystem g i a) x.val ∧ IsSimpleRoot (heightSystem g i a) y.val := by
  obtain ⟨x, hx, hmax, hxroot⟩ := heightRoot_in_component g i a 1 one_ne_zero hS hcomp z
  obtain ⟨y, hy, hmin, hyroot⟩ := heightRoot_in_component g i a (-1) (by norm_num) hS hcomp z
  refine ⟨x, y, hx, hy, ?_, hsimple _ hxroot, hsimple _ hyroot⟩
  intro hxy
  subst y
  let f := g - linearTilt i a
  let A := evalDerivative f x.val
  let ei : σ → ℝ := Pi.single i 1
  have hx' : x.val ∈ connectedComponentIn S z.val :=
    connectedComponentIn_eq_image z.property ▸ mem_image_of_mem Subtype.val hx
  have hmax' : IsMaxOn (fun e : σ → ℝ => (1 : ℝ) * e i) (connectedComponentIn S z.val) x.val := by
    rw [connectedComponentIn_eq_image z.property]
    rintro _ ⟨t, ht, rfl⟩
    exact hmax ht
  have hF := (aeval_hasStrictFDerivAt f x.val).hasFDerivAt
  have hxsub := Eq.mp (congrArg (fun T => x.val ∈ connectedComponentIn T z.val) hS) hx'
  have hm := Eq.mp (congrArg (fun T =>
    IsMaxOn (fun e : σ → ℝ => (1 : ℝ) * e i) (connectedComponentIn T z.val) x.val) hS) hmax'
  obtain ⟨hlevel, hpartial⟩ := height_max_conditions hF hxsub one_ne_zero hm
  have hver : A ei ≠ 0 := by
    intro he
    apply (hsimple _ hxroot).2
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have hentry : systemJacobian (heightSystem g i a) x.val i j = A (Pi.single j 1) := by
      simp only [systemJacobian, Matrix.of_apply, heightSystem, ite_true,
        map_sub, pderiv_C, sub_zero, A, f, evalDerivative_single]
    rw [hentry]
    by_cases hj : j = i
    · simpa only [hj, ei] using he
    · exact hpartial j hj
  let sign := -A ei
  let v := sign • ei
  have hsign : sign ≠ 0 := neg_ne_zero.mpr hver
  have hpos : 0 < sign * v i := by
    simpa [v, ei, pow_two] using sq_pos_of_ne_zero hsign
  have hslope : A v < 0 := by
    have he : A v = -(A ei) ^ 2 := by
      simp [v, sign, smul_eq_mul, pow_two]
    rw [he]
    exact neg_neg_of_pos (sq_pos_of_ne_zero hver)
  have hflat : IsMaxOn (fun e : σ → ℝ => sign * e i) (connectedComponentIn S z.val) x.val := by
    rw [connectedComponentIn_eq_image z.property]
    rintro _ ⟨t, ht, rfl⟩
    have hu := hmax ht
    have hl := hmin ht
    change (1 : ℝ) * t.val i ≤ 1 * x.val i at hu
    change (-1 : ℝ) * t.val i ≤ -1 * x.val i at hl
    have he : t.val i = x.val i := by linarith
    change sign * t.val i ≤ sign * x.val i
    rw [he]
  exact no_ascending_segment hS hx' i sign hflat hpos
    ((eventually_lt_of_directional_neg hF hslope).mono fun _ hs => hs.le.trans hlevel.le)

end RealAlgebraicSets
