import SchubertSandwich.Paper.ConditionalShiftScale
import SchubertSandwich.Paper.ConditionalRegularPersistenceLifts

/-! # Radial clearance and inverse conditioning for shifted cubes -/

noncomputable section

namespace Sandwich

open CompactIncidence ConditionalCounting CubeCovers Matrix Metric Schubert.FinPermutation Set

/-- The dyadic cube side is the radix used to place the translated intervals. -/
theorem dyadicCubeSide_cast_targetRadix (p : ℕ) :
    (dyadicCubeSide p : ℝ) = targetRadix p := by
  simp only [dyadicCubeSide, targetRadix, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat]

/-- The center evaluation tolerance is the cube of the shifted side length. -/
theorem dyadicCubeEvalError_cast_targetRadix (p : ℕ) :
    (dyadicCubeEvalError p : ℝ) = targetRadix p ^ 3 := by
  simp only [dyadicCubeEvalError, targetRadix, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat,
    ← inv_pow, ← pow_mul, Nat.mul_comm 3]

variable {n p : ℕ}

local notation "d" => coordinateDimension n
local notation "X" => (Fin d → ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "h" => targetRadix p
local notation "K" => (coverBound n : ℝ)
local notation "m" => shiftedGridCount d
local notation "rad" => (fun i : Fin d => Fin.val i < n * (n - 1))

private theorem shifted_small_terms (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : h ≤ τ / (shiftedMeshScale d : ℝ)) :
    h ^ 3 + K * h ≤ τ / (2 * (d : ℝ)) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast coordinateDimension_pos hn
  have hm : (1 : ℝ) ≤ m := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.two_pow_pos (shiftedGridBits d)))
  have hscale := shiftedScale_spec hn hτ hsmall
  have hm' : (1 : ℝ) / (500 * m) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hm])
  have hc : (2 * (d : ℝ) / τ) * (τ / (2 * (d : ℝ))) = 1 := by
    field_simp [hd.ne', hτ.ne']
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (d : ℝ) / τ)).mp
    (hscale.1.trans (hscale.2.1.trans (hm'.trans_eq hc.symm)))

section Regularity

variable (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)

local notation "F" => schubertCoords u v w bal
local notation "W" => schubertWords u v w

private theorem schubert_value_norm_sub_le (x y : X) : ‖F y - F x‖ ≤ K * ‖y - x‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
    (fun a _ => (contDiff_schubertCoords 1 u v w bal).differentiable (by norm_num) a)
    _ (convex_univ : Convex ℝ (univ : Set X)) trivial trivial
  intro a _
  simpa only [coverBound_cast, coordinateDimension] using (analytic_bounds_global n u v w bal a a).1

private theorem shifted_nearby_regular (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : h ≤ τ / (shiftedMeshScale d : ℝ)) {t x y : X}
    (havoid : ¬ NearPolarExceptional u v w bal τ t) (hroot : F x = t)
    (hnear : ‖y - x‖ ≤ h) (hy : ∀ i, rad i → y i ∈ Icc (0 : ℝ) 1) :
    let ω := wrapLiftedSchubertSource u v w bal y hy
    ω ∈ polarParameterInterior W ∧ ¬ NearSingular (evImPolarDerivative u v w bal ω) τ := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_iff.mpr (coordinateDimension_pos hn)
  have hm : K * h ≤ τ := by
    calc
      _ ≤ h ^ 3 + K * h := le_add_of_nonneg_left (pow_nonneg (targetRadix_pos p).le _)
      _ ≤ τ / (2 * (d : ℝ)) := shifted_small_terms hn hτ hsmall
      _ ≤ τ := div_le_self hτ.le (by linarith only [hd])
  have hc : ‖F y - t‖ ≤ τ := by
    rw [← hroot]
    exact (schubert_value_norm_sub_le u v w bal x y).trans
      ((mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg _)).trans hm)
  exact polarSource_regular_of_close u v w bal havoid _ (by rwa [evIm_wrapLifted])

/-- Each radius of a true preimage is more than one mesh width from both boundary faces. -/
theorem shiftedRoot_radial_margin (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : h ≤ τ / (shiftedMeshScale d : ℝ)) {t x : X}
    (havoid : ¬ NearPolarExceptional u v w bal τ t) (hroot : F x = t)
    (hx : ∀ i, rad i → x i ∈ Icc (0 : ℝ) 1) (i : Fin d) (hi : rad i) :
    h < x i ∧ x i < 1 - h := by
  classical
  have noEndpoint (e : ℝ) (he : e = 0 ∨ e = 1) (hclose : |e - x i| ≤ h) : False := by
    have heI : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> norm_num
    let y := Function.update x i e
    have hyrad (j : Fin d) (hj : rad j) : y j ∈ Icc (0 : ℝ) 1 := by
      by_cases hj' : j = i
      · subst j
        simpa only [y, Function.update_self] using heI
      · simpa only [y, Function.update_of_ne hj'] using hx j hj
    have hy : ‖y - x‖ ≤ h := by
      apply (pi_norm_le_iff_of_nonneg (targetRadix_pos p).le).mpr
      intro j
      change |y j - x j| ≤ h
      by_cases hj' : j = i
      · subst j
        simpa only [y, Function.update_self] using hclose
      · simp only [y, Function.update_of_ne hj', sub_self, abs_zero]
        exact (targetRadix_pos p).le
    have hregular := shifted_nearby_regular u v w bal hn hτ hsmall havoid hroot hy hyrad
    have hinterior :=
      (wrapLiftedSchubertSource_mem_interior u v w bal y hyrad).mp hregular.1 i hi
    rw [show y i = e from Function.update_self i e x] at hinterior
    rcases he with rfl | rfl
    · exact (lt_irrefl (0 : ℝ)) hinterior.1
    · exact (lt_irrefl (1 : ℝ)) hinterior.2
  constructor
  · by_contra! hh
    apply noEndpoint 0 (Or.inl rfl)
    simpa only [zero_sub, abs_neg, abs_of_nonneg (hx i hi).1] using hh
  · by_contra! hh
    apply noEndpoint 1 (Or.inr rfl)
    rw [abs_of_nonneg (sub_nonneg.mpr (hx i hi).2)]
    linarith only [hh]

private theorem shiftedCenter_derivative_lower (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : h ≤ τ / (shiftedMeshScale d : ℝ)) {t x q : X}
    (havoid : ¬ NearPolarExceptional u v w bal τ t) (hroot : F x = t)
    (hnear : ‖q - x‖ ≤ h) (hq : ∀ i, rad i → q i ∈ Icc (0 : ℝ) 1) (a : X) :
    (τ / (d : ℝ)) * ‖a‖ ≤ ‖fderiv ℝ F q a‖ := by
  let D := fderiv ℝ (schubertEuclideanCoords u v w bal) (WithLp.toLp 2 q)
  have hregular := (shifted_nearby_regular u v w bal hn hτ hsmall havoid hroot hnear hq).2
  rw [evImPolarDerivative_wrapLifted] at hregular
  have hd : (0 : ℝ) < d := by exact_mod_cast coordinateDimension_pos hn
  have hsqrt : Real.sqrt (d : ℝ) ≤ d := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hd.le, by exact_mod_cast (show d ≤ d ^ 2 by simpa [pow_two] using Nat.le_mul_self d)⟩
  have htransport :
      D (WithLp.toLp 2 a) = WithLp.toLp 2 (fderiv ℝ F q a) :=
    fderiv_toLp_two_apply ((contDiff_schubertCoords 1 u v w bal).differentiable (by norm_num) q) a
  by_cases ha : a = 0
  · simp [ha]
  have ha' : (WithLp.toLp 2 a : E) ≠ 0 := fun he => ha ((WithLp.toLp_injective 2) he)
  have hbound : τ * ‖a‖ ≤ (d : ℝ) * ‖fderiv ℝ F q a‖ := by
    calc
      _ ≤ τ * ‖WithLp.toLp 2 a‖ :=
        mul_le_mul_of_nonneg_left (norm_toLp_two_ge _) hτ.le
      _ ≤ ‖D (WithLp.toLp 2 a)‖ := (lt_norm_apply_of_not_nearSingular hregular ha').le
      _ ≤ Real.sqrt (d : ℝ) * ‖fderiv ℝ F q a‖ := by rw [htransport]; exact norm_toLp_two_le _
      _ ≤ _ := mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hd).mpr (by simpa only [mul_comm] using hbound)

/-- On a cube containing a true preimage, the rounded derivative passes the inverse test.
The Euclidean regularity margin bounds the derivative below and its rational inverse above. -/
theorem shiftedCube_inverse_condition (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : h ≤ τ / (shiftedMeshScale d : ℝ)) {t x q : X}
    (havoid : ¬ NearPolarExceptional u v w bal τ t) (hroot : F x = t)
    (hnear : ‖q - x‖ ≤ h) (hq : ∀ i, rad i → q i ∈ Icc (0 : ℝ) 1)
    (data : RationalAffineData d)
    (hdata : data.Approximates F (schubertBranchMarker u v w bal) q (dyadicCubeEvalError p)) :
    (∀ a, (τ / (d : ℝ)) * ‖a‖ ≤ ‖fderiv ℝ F q a‖) ∧
      dyadicCubeGood p data ∧ ‖data.realInverse‖ ≤ 2 * (d : ℝ) / τ := by
  have hL := shiftedCenter_derivative_lower u v w bal hn hτ hsmall havoid hroot hnear hq
  let β := τ / (2 * (d : ℝ))
  have hd : (0 : ℝ) < d := by exact_mod_cast coordinateDimension_pos hn
  have hβ : 0 < β := by dsimp [β]; positivity
  have hδ : (dyadicCubeEvalError p : ℝ) ≤ β := by
    rw [dyadicCubeEvalError_cast_targetRadix]
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (targetRadix_pos p).le)).trans
      (shifted_small_terms hn hτ hsmall)
  have hA (a : X) : β * ‖a‖ ≤ ‖data.realLinear a‖ := by
    have he : ‖fderiv ℝ F q a - data.realLinear a‖ ≤ β * ‖a‖ := by
      apply ((fderiv ℝ F q - data.realLinear).le_opNorm a).trans
      exact mul_le_mul_of_nonneg_right (hdata.2.1.trans hδ) (norm_nonneg _)
    have hsum : ‖fderiv ℝ F q a‖ ≤ ‖fderiv ℝ F q a - data.realLinear a‖ +
        ‖data.realLinear a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (fderiv ℝ F q a - data.realLinear a)
        (data.realLinear a)
    have hβ₂ : τ / (d : ℝ) = 2 * β := by dsimp [β]; ring
    have ha := hL a
    rw [hβ₂, mul_assoc] at ha
    linarith only [he, hsum, ha]
  have hinj : Function.Injective data.realLinear := by
    intro a b hab
    by_contra hne
    have hb := hA (a - b)
    rw [map_sub, hab, sub_self, norm_zero] at hb
    exact (not_lt_of_ge hb) (mul_pos hβ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have hdet : data.linear.det ≠ 0 := by
    apply (not_congr data.real_det_eq_zero_iff).mp
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp hinj))
  have hInv : ‖data.realInverse‖ ≤ 2 * (d : ℝ) / τ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro a
    have ha := hA (data.realInverse a)
    rw [show data.realLinear (data.realInverse a) = a from (data.realEquiv hdet).apply_symm_apply a]
      at ha
    have hrecip : (2 * (d : ℝ) / τ) * β = 1 := by dsimp [β]; field_simp [hd.ne', hτ.ne']
    have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2 * (d : ℝ) / τ)
    rwa [← mul_assoc, hrecip, one_mul] at hb
  have hscale := shiftedScale_spec hn hτ hsmall
  have hm : (1 : ℝ) ≤ m := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.two_pow_pos (shiftedGridBits d)))
  have hm' : (1 : ℝ) / (500 * m) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hm])
  refine ⟨hL, ⟨hdet, ?_⟩, hInv⟩
  change ‖data.realInverse‖ * ((dyadicCubeEvalError p : ℝ) + K * (dyadicCubeSide p : ℝ)) ≤ 1 / 4
  rw [dyadicCubeEvalError_cast_targetRadix, dyadicCubeSide_cast_targetRadix]
  have hh := (targetRadix_pos p).le
  exact (mul_le_mul_of_nonneg_right hInv
    (add_nonneg (pow_nonneg hh _) (mul_nonneg (Nat.cast_nonneg _) hh))).trans
    (hscale.1.trans (hscale.2.1.trans hm'))

end Regularity

end Sandwich
