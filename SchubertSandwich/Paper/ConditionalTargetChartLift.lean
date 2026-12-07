import SchubertSandwich.Paper.ConditionalTargetSemicircles
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # The derivative of the normalized chart lift -/

noncomputable section

namespace Sandwich

open CompactIncidence Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- The sine and cosine of the full turn determine an angle up to an integral shift. -/
private theorem turn_eq_add_int {x y : ℝ}
    (hc : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * y))
    (hs : Real.sin (2 * Real.pi * x) = Real.sin (2 * Real.pi * y)) :
    ∃ z : ℤ, x = y + (z : ℝ) := by
  have he : Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I) =
      Complex.exp ((↑(2 * Real.pi * y) : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, hc, hs]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have him := congrArg Complex.im hk
  simp [Complex.mul_im, Complex.mul_re] at him
  refine ⟨k, mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ?_⟩
  linarith

private theorem chartLift_apply {n : ℕ} (c : TargetChart n) (x : c.Free → ℝ)
    (k : Fin d[n]) :
    c.lift x k = if k.val < n * (n - 1) then c.coordinate x k
      else rationalSemicircleAngle (c.negative k) (c.coordinate x k) := rfl

private theorem hasDerivAt_chartAngle (negative : Bool) (t : ℝ) :
    HasDerivAt (rationalSemicircleAngle negative) (1 / (1 + t ^ 2) / Real.pi) t :=
  ((Real.hasDerivAt_arctan t).div_const Real.pi).add_const (if negative then 1 / 2 else 0)

private def chartSlope {n : ℕ} (c : TargetChart n) (x : c.Free → ℝ) (i : c.Free) : ℝ :=
  if i.val.val < n * (n - 1) then 1 else 1 / (1 + x i ^ 2) / Real.pi

private def chartLiftRow {n : ℕ} (c : TargetChart n) (x : c.Free → ℝ) (k : Fin d[n]) :
    (c.Free → ℝ) →L[ℝ] ℝ := by
  classical
  exact if h : ∀ f ∈ c.face, k ≠ f.1.val then
    chartSlope c x ⟨k, h⟩ • ContinuousLinearMap.proj ⟨k, h⟩ else 0

private theorem chartLift_hasFDerivAt {n : ℕ} (c : TargetChart n) (x : c.Free → ℝ) :
    HasFDerivAt c.lift (ContinuousLinearMap.pi (chartLiftRow c x)) x := by
  classical
  apply hasFDerivAt_pi.mpr
  intro k
  by_cases hk : ∀ f ∈ c.face, k ≠ f.1.val
  · let i : c.Free := ⟨k, hk⟩
    have hp : HasFDerivAt (fun y : c.Free → ℝ => y i) (ContinuousLinearMap.proj i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : c.Free => ℝ) i).hasFDerivAt
    by_cases hr : k.val < n * (n - 1)
    · simpa only [chartLift_apply, TargetChart.coordinate, chartLiftRow, chartSlope, i,
        dite_eq_left hk, ite_eq_left hr, one_smul, ContinuousLinearMap.pi_apply] using hp
    · let slope := 1 / (1 + x i ^ 2) / Real.pi
      have hangle : HasFDerivAt (rationalSemicircleAngle (c.negative k))
          (ContinuousLinearMap.toSpanSingleton ℝ slope) (x i) :=
        (hasDerivAt_chartAngle (c.negative k) (x i)).hasFDerivAt
      have ha : HasFDerivAt (fun y : c.Free → ℝ => rationalSemicircleAngle (c.negative k) (y i))
          (slope • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : c.Free => ℝ) i) x := by
        have he : slope • (ContinuousLinearMap.proj i : (c.Free → ℝ) →L[ℝ] ℝ) =
            (ContinuousLinearMap.toSpanSingleton ℝ slope).comp (ContinuousLinearMap.proj i) := by
          apply ContinuousLinearMap.ext
          intro y
          change slope * y i = y i * slope
          exact mul_comm _ _
        rw [he]
        exact hangle.comp x hp
      simpa only [chartLift_apply, TargetChart.coordinate, chartLiftRow, chartSlope, i,
        slope, dite_eq_left hk, ite_eq_right hr, ContinuousLinearMap.pi_apply] using ha
  · simp only [chartLift_apply, TargetChart.coordinate, chartLiftRow, dite_eq_right hk]
    exact hasFDerivAt_const _ _

/-- The free chart coordinate has a single lifted derivative column of norm at most one. -/
theorem TargetChart.liftColumn_norm {n : ℕ} (c : TargetChart n) (x : c.Free → ℝ)
    (i : c.Free) [DecidableEq c.Free] :
    ‖WithLp.toLp 2 (fderiv ℝ c.lift x (Pi.single i 1))‖ ≤ 1 := by
  classical
  have he : fderiv ℝ c.lift x (Pi.single i 1) = Pi.single i.val (chartSlope c x i) := by
    rw [(chartLift_hasFDerivAt c x).fderiv]
    funext k
    rw [ContinuousLinearMap.pi_apply]
    by_cases hi : k = i.val
    · subst k
      rw [chartLiftRow, dite_eq_left i.property]
      simp
    · by_cases hk : ∀ f ∈ c.face, k ≠ f.1.val
      · have hne : (⟨k, hk⟩ : c.Free) ≠ i := fun he => hi (congrArg Subtype.val he)
        rw [chartLiftRow, dite_eq_left hk]
        simp [hne, hi]
      · rw [chartLiftRow, dite_eq_right hk]
        simp [hi]
  rw [he]
  change ‖PiLp.single (β := fun _ : Fin d[n] => ℝ) 2 i.val (chartSlope c x i)‖ ≤ _
  rw [PiLp.norm_single, Real.norm_eq_abs]
  unfold chartSlope
  split
  · simp
  · have hp := rationalSemicircleAngle_bound (c.negative i.val) (x i)
    have h₀ : 0 < 1 / (1 + (x i) ^ 2) / Real.pi := by positivity
    rw [abs_of_pos h₀, div_div, mul_comm]
    exact hp.2

/-- The chart evaluation is differentiable, including at the closed chart boundary. -/
theorem TargetChart.map_differentiable {n : ℕ} (c : TargetChart n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) : Differentiable ℝ (c.map u v w bal) :=
  ((contDiff_schubertCoords 1 u v w bal).differentiable (by norm_num)).comp
    (fun x => (chartLift_hasFDerivAt c x).differentiableAt)

/-- The chart evaluation differentiates by the chain rule through its lift. -/
theorem TargetChart.map_derivative {n : ℕ} (c : TargetChart n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (x h : c.Free → ℝ) :
    fderiv ℝ (c.map u v w bal) x h =
      fderiv ℝ (schubertCoords u v w bal) (c.lift x) (fderiv ℝ c.lift x h) := by
  have hf := (contDiff_schubertCoords 1 u v w bal).differentiable (by norm_num)
  rw [TargetChart.map, ((hf (c.lift x)).hasFDerivAt.comp x
    (chartLift_hasFDerivAt c x)).fderiv, (chartLift_hasFDerivAt c x).fderiv]
  rfl

private theorem chartCoordinate_radial {n : ℕ} (c : TargetChart n)
    (y v : Fin d[n] → ℝ)
    (hface : ∀ f ∈ c.face, y f.1.val = if f.2 then 1 else 0)
    {k : Fin d[n]} (hk : k.val < n * (n - 1)) :
    c.coordinate (fun i => if i.val.val < n * (n - 1) then y i.val else v i.val) k =
      y k := by
  classical
  unfold TargetChart.coordinate
  split
  · exact ite_eq_left hk
  · rename_i hmissing
    cases hf : c.face with
    | none => exact (hmissing (by simp [hf])).elim
    | some f =>
      have hmem : f ∈ c.face := by simp [hf]
      have h : k = f.1.val := by
        by_contra hne
        apply hmissing
        intro f' hf'
        have hm : f' ∈ some f := hf ▸ hf'
        have he : f = f' := by simpa only [Option.mem_some_iff] using hm
        rwa [← he]
      subst k
      simpa only [hf, Option.any] using (hface f hmem).symm

/-- Every polar representative has a signed product chart on its given radial face,
with equality of lifted coordinates up to integral shifts in the angles. -/
theorem targetChart_representative {n : ℕ} (y : Fin d[n] → ℝ) (hy : y ∈ Set.Icc 0 1)
    (face : Option ({i : Fin d[n] // i.val < n * (n - 1)} × Bool))
    (hface : ∀ f ∈ face, y f.1.val = if f.2 then 1 else 0) :
    ∃ (c : TargetChart n) (x : c.Free → ℝ) (m : Fin d[n] → ℤ),
      c.face = face ∧ x ∈ c.domain ∧
        (∀ i : Fin d[n], i.val < n * (n - 1) → m i = 0) ∧
        c.lift x = y + fun i => (m i : ℝ) := by
  classical
  let angle (i : Fin d[n]) := 2 * Real.pi * y i
  have hc (i : Fin d[n]) := rationalSemicircle_cover (Real.cos (angle i)) (Real.sin (angle i))
    (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _)
  choose negative v hv hsem using hc
  let c : TargetChart n := ⟨negative, face⟩
  let x : c.Free → ℝ := fun i => if i.val.val < n * (n - 1) then y i.val else v i.val
  have hx : x ∈ c.domain := by
    intro i
    unfold x
    split
    · exact ⟨hy.1 i.val, hy.2 i.val⟩
    · exact hv i.val
  have hshift (i : Fin d[n]) :
      ∃ m : ℤ, (i.val < n * (n - 1) → m = 0) ∧ c.lift x i = y i + (m : ℝ) := by
    by_cases hi : i.val < n * (n - 1)
    · refine ⟨0, fun _ => rfl, ?_⟩
      simp only [chartLift_apply, ite_eq_left hi, Int.cast_zero, add_zero]
      exact chartCoordinate_radial c y v hface hi
    have hfree : ∀ f ∈ c.face, i ≠ f.1.val := by
      intro f _ he
      exact hi (he.symm ▸ f.1.property)
    have hiEval : c.lift x i = rationalSemicircleAngle (negative i) (v i) := by
      simp only [chartLift_apply, TargetChart.coordinate, dite_eq_left hfree, ite_eq_right hi]
      change rationalSemicircleAngle (negative i) (if i.val < n * (n - 1) then y i else v i) = _
      rw [ite_eq_right hi]
    have hs := rationalSemicircle_angle (negative i) (v i)
    dsimp only at hs
    rw [hsem i] at hs
    have htrig := Prod.mk.inj hs
    obtain ⟨m, hm⟩ := turn_eq_add_int htrig.1.symm htrig.2.symm
    refine ⟨m, fun h => (hi h).elim, ?_⟩
    rwa [hiEval]
  choose m hmzero hmeq using hshift
  refine ⟨c, x, m, rfl, hx, hmzero, ?_⟩
  funext i
  exact hmeq i

end Sandwich
