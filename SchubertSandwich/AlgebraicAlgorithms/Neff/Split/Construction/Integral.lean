
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourPanelBounds
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Moment.Approximation

/-! # The three panel sums on a splitting triangle -/

namespace PolynomialSystems

open Complex Polynomial Finset Set
open scoped Polynomial BigOperators

/-- Evaluate both oblique sides from the center and combine them with the vertical side. -/
noncomputable def neffSplitIntegralPanels (q : ℂ[X]) (right : Bool) (x γ : ℝ)
    (denominator precision samples degree moment : ℕ) : ℂ :=
  let radius := neffGeometricRadius denominator precision samples
  let T := neffSplitTriangle right x radius γ
  let f := neffMomentIntegrand q moment
  let t := neffRayParameter denominator precision samples
  contourPanelSum T.first T.second f (samples + 1) degree t +
    contourPanelSum T.second T.third f 16 degree (uniformContourParameter 16) -
    contourPanelSum T.first T.third f (samples + 1) degree t

/-- The total error is the common Taylor bound multiplied by the perimeter.
The first panel, geometric panels and uniform vertical panels all share one
positive distance lower bound. -/
theorem neffSplitIntegralPanels_error {ι : Type*} [Fintype ι] {q : ℂ[X]} (roots : ι → ℂ)
    (lead : ℂ) (hlead : lead ≠ 0) (hq : q = C lead * ∏ i, (X - C (roots i)))
    (right : Bool) {x cap low high bound : ℝ} (hx : |x| ≤ cap)
    (hlow : 0 ≤ low) (hband : low < high) (hbound : high ≤ bound) (hbound₁ : bound ≤ 1)
    {denominator : ℕ} (hden : 0 < denominator) (precision samples degree moment : ℕ)
    (hstep : 4 * (1 / (denominator : ℝ)) * (1 + bound ^ 2) ≤ (high - low) / 2)
    (hγlower : 8 / (denominator : ℝ) ≤ (low + high) / 2)
    (hcap : 4 * cap ≤ neffGeometricRadius denominator precision samples)
    (hrootCap : ∀ i, |(roots i).re| ≤ cap)
    (hroot : ∀ i, |(roots i).im| < low * |(roots i).re - x| ∨
      high * |(roots i).re - x| < |(roots i).im|)
    (hcenter : ∀ i, 8 * (1 / 2 : ℝ) ^ precision ≤ ‖(x : ℂ) - roots i‖) :
    let R := neffGeometricRadius denominator precision samples
    let γ := (low + high) / 2
    let T := neffSplitTriangle right x R γ
    let B := cap + 8 * R
    let δ := (1 / 2 : ℝ) ^ precision / denominator
    ‖T.integral (neffMomentIntegrand q moment) -
      neffSplitIntegralPanels q right x γ denominator precision samples degree moment‖ ≤
      (((Fintype.card ι : ℝ) * B ^ moment / (2 * δ)) * (1 / 2 : ℝ) ^ degree) * (6 * R) := by
  let R := neffGeometricRadius denominator precision samples
  change 4 * cap ≤ R at hcap
  let γ := (low + high) / 2
  let T := neffSplitTriangle right x R γ
  let B := cap + 8 * R
  let δ₀ := (1 / 2 : ℝ) ^ precision
  let δ := δ₀ / denominator
  let f := neffMomentIntegrand q moment
  let E := ((Fintype.card ι : ℝ) * B ^ moment / (2 * δ)) * (1 / 2 : ℝ) ^ degree
  have hcap₀ := (abs_nonneg x).trans hx
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hd : 0 < (denominator : ℝ) := by exact_mod_cast hden
  have hδ : 0 < δ := div_pos hδ₀ hd
  have hR₀ : δ₀ ≤ R := by
    apply le_mul_of_one_le_right hδ₀.le
    exact one_le_pow₀ (by linarith [one_div_nonneg.mpr hd.le])
  have hR := hδ₀.trans_le hR₀
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hγ₁ : γ ≤ 1 := by dsimp [γ]; linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hRay (i : ι) : |(roots i).im| ≠ γ * |(roots i).re - x| := by
    have hγ₀ : low ≤ γ := by dsimp [γ]; linarith
    have hγh : γ ≤ high := by dsimp [γ]; linarith
    exact (hroot i).elim
      (fun hlo => (hlo.trans_le (mul_le_mul_of_nonneg_right hγ₀ (abs_nonneg _))).ne)
      (fun hhi => ((mul_le_mul_of_nonneg_right hγh (abs_nonneg _)).trans_lt hhi).ne')
  have havoid (i : ι) : T.Avoids (roots i) :=
    neffSplitTriangle_avoids right hx (by linarith) hγ.le (hrootCap i) (hRay i)
  have hlen₀ : ‖T.second - T.first‖ ≤ 2 * R :=
    splittingOblique_length_le right (!right) x hR.le hγ.le hγ₁
  have hlen₂ : ‖T.third - T.first‖ ≤ 2 * R :=
    splittingOblique_length_le right right x hR.le hγ.le hγ₁
  have hlen₁ : ‖T.third - T.second‖ ≤ 2 * R := by
    have h := splittingVertical_length right x hR.le hγ.le
    change ‖T.third - T.second‖ = 2 * R * γ at h
    rw [h]
    exact mul_le_of_le_one_right (by positivity) hγ₁
  have hnorm₀ : ‖T.first‖ ≤ cap + 2 * R := by
    change ‖(x : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hnorm₁ : ‖T.second‖ ≤ cap + 2 * R :=
    splittingVertex_norm_le right (!right) hx hR.le hγ.le hγ₁
  let d := fun (a b : ℂ) (t : ℕ → ℝ) (i : ℕ) => ‖contourPoint a b (t (i + 1)) - contourPoint a b
    (t i)‖
  have estimate {a b : ℂ} {count : ℕ} {t : ℕ → ℝ}
      (ha : ‖a‖ ≤ cap + 2 * R) (hab : ‖b - a‖ ≤ 2 * R)
      (havoid : ∀ i, ContourAvoids a b (roots i))
      (h₀ : t 0 = 0) (h₁ : t count = 1) (ht : ∀ i ≤ count, t i ∈ Set.Icc 0 1)
      (hm : ∀ i < count, t i < t (i + 1))
      (hd : ∀ i < count, δ ≤ d a b t i)
      (hsep : ∀ i < count, ∀ j, 4 * d a b t i ≤ ‖contourPoint a b (t i) - roots j‖) :
      ‖contourSegmentIntegral a b f - contourPanelSum a b f count degree t‖ ≤ E * ‖b - a‖ := by
    have hn (i : ℕ) (hi : i < count) : ‖contourPoint a b (t i)‖ + 2 * d a b t i ≤ B := by
      have h := norm_contourPoint_add_panel_le a b (ht i hi.le) (ht (i + 1) (by omega)) (hm i hi).le
      change _ + 2 * d a b t i ≤ _ at h
      dsimp [B]
      linarith
    exact contourPanelSum_moment_error roots lead hlead hq havoid count degree moment t (d a b t)
      h₀ h₁ ht (fun i hi => (hm i hi).le) hB hδ hd (fun _ _ => le_rfl) hn hsep
  let t := neffRayParameter denominator precision samples
  obtain ⟨ht₀, ht₁, ht, htmono⟩ := neffRayParameter_spec hden precision samples
  have hRayPanel (upper : Bool) (i : ℕ) :
      δ ≤ d T.first ((x : ℂ) + (R : ℂ) * neffSplitDirection right upper γ) t i :=
    neffRayPanels_length_lower hden precision samples
      (neffSplitDirection_norm_bounds right upper hγ.le hγ₁).1 i
  have hRayQuarter (upper : Bool) (i : ℕ) (j : ι) :
      4 * d T.first ((x : ℂ) + (R : ℂ) * neffSplitDirection right upper γ) t i ≤
        ‖contourPoint T.first ((x : ℂ) + (R : ℂ) * neffSplitDirection right upper γ)
          (t i) - roots j‖ :=
    neffRayPanels_quarterDistance hden precision samples hlow hband.le hbound hbound₁ hstep
      (neffSplitDirection_abs_re right upper γ) (neffSplitDirection_abs_im right upper hγ.le)
      (hroot j) (hcenter j) i
  have hrev (i : ι) : ContourAvoids T.first T.third (roots i) := by
    intro t ht har
    apply (havoid i).2.2 (1 - t) (by exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have h : contourPoint T.third T.first (1 - t) = contourPoint T.first T.third t := by
      simp only [contourPoint, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rwa [h]
  have et₀ := estimate hnorm₀ hlen₀ (fun i => (havoid i).1) ht₀ ht₁ ht htmono
    (fun i _ => hRayPanel (!right) i) (fun i _ => hRayQuarter (!right) i)
  have et₂ := estimate hnorm₀ hlen₂ hrev ht₀ ht₁ ht htmono
    (fun i _ => hRayPanel right i) (fun i _ => hRayQuarter right i)
  obtain ⟨hv₀, hv₁, hv, hvmono⟩ := uniformContourParameter_spec (by decide : 0 < 16)
  have hdVert (i : ℕ) : δ ≤ d T.second T.third (uniformContourParameter 16) i := by
    have he := uniformContourPanel_length T.second T.third (by decide : 0 < 16) i
    change d T.second T.third (uniformContourParameter 16) i = ‖T.third - T.second‖ / 16 at he
    have hh := splittingVertical_length right x hR.le hγ.le
    change ‖T.third - T.second‖ = _ at hh
    rw [he, hh]
    have hγ' : 8 / (denominator : ℝ) ≤ γ := hγlower
    have h := mul_le_mul (by exact hR₀) hγ' (by positivity : 0 ≤ 8 / (denominator : ℝ)) hR.le
    calc
      δ = (δ₀ * (8 / (denominator : ℝ))) / 8 := by dsimp [δ]; ring
      _ ≤ (R * γ) / 8 := div_le_div_of_nonneg_right h (by norm_num)
      _ = _ := by ring
  have et₁ := estimate hnorm₁ hlen₁ (fun i => (havoid i).2.1) hv₀ hv₁ hv
    (fun i _ => hvmono i) (fun i _ => hdVert i)
    (fun i _ j => neffVerticalPanels_quarterDistance right hR hγ.le hγ₁ hx hcap (hrootCap j) i)
  change ‖T.integral f - neffSplitIntegralPanels q right x γ denominator precision samples
    degree moment‖ ≤ _
  let e₀ := contourSegmentIntegral T.first T.second f - contourPanelSum T.first T.second f
    (samples + 1) degree t
  let e₁ := contourSegmentIntegral T.second T.third f -
    contourPanelSum T.second T.third f 16 degree (uniformContourParameter 16)
  let e₂ := contourSegmentIntegral T.first T.third f - contourPanelSum T.first T.third f
    (samples + 1) degree t
  have he : T.integral f - neffSplitIntegralPanels q right x γ denominator precision samples
    degree moment =
      e₀ + e₁ - e₂ := by
    change contourSegmentIntegral T.first T.second f + contourSegmentIntegral T.second T.third f +
      contourSegmentIntegral T.third T.first f - _ = _
    rw [contourSegmentIntegral_symm T.first T.third]
    dsimp [neffSplitIntegralPanels, e₀, e₁, e₂, T, R, f, t]
    ring
  rw [he]
  change ‖e₀ + e₁ - e₂‖ ≤ E * (6 * R)
  have htri := (norm_sub_le (e₀ + e₁) e₂).trans (add_le_add (norm_add_le e₀ e₁) le_rfl)
  have h₀ := et₀.trans (mul_le_mul_of_nonneg_left hlen₀ hE)
  have h₁ := et₁.trans (mul_le_mul_of_nonneg_left hlen₁ hE)
  have h₂ := et₂.trans (mul_le_mul_of_nonneg_left hlen₂ hE)
  change ‖e₀‖ ≤ E * (2 * R) at h₀
  change ‖e₁‖ ≤ E * (2 * R) at h₁
  change ‖e₂‖ ≤ E * (2 * R) at h₂
  linarith

end PolynomialSystems
