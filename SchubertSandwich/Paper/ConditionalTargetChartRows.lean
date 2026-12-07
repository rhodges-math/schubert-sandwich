import SchubertSandwich.Paper.ConditionalTargetCharts
import SchubertSandwich.ConditionalCounting.AdjointExpansion
import SchubertSandwich.CompactIncidence.CoordinateNorms

/-! # Left normals for full charts and radial faces -/

noncomputable section

namespace Sandwich

open CompactIncidence ConditionalCounting
open scoped RealInnerProductSpace

/-- Fixing one radial endpoint removes at least that coordinate from the domain basis. -/
theorem TargetChart.freeCard_lt {n : ℕ} (c : TargetChart n) [Fintype c.Free]
    {face} (hf : face ∈ c.face) : Fintype.card c.Free < 2 * (n * n) := by
  have h : ¬ (∀ f ∈ c.face, face.1.val ≠ f.1.val) := fun hh => hh face hf rfl
  simpa only [Fintype.card_fin] using
    Fintype.card_subtype_lt (p := fun i => ∀ f ∈ c.face, i ≠ f.1.val) (x := face.1.val) h

/-- A derivative with fewer columns than rows has a unit left null vector. -/
private theorem exists_unit_adjoint_null {d : ℕ} {ι : Type*} [Fintype ι] (hd : Fintype.card ι < d)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ v, ‖v‖ = 1 ∧ T.adjoint v = 0 := by
  classical
  have hni : ¬ Function.Injective T.adjoint := by
    intro hi
    have he := LinearMap.finrank_le_finrank_of_injective
      (f := T.adjoint.toLinearMap) hi
    have hc : d ≤ Fintype.card ι := by simpa using he
    exact hd.not_ge hc
  rw [Function.Injective] at hni
  push Not at hni
  obtain ⟨u, w, hvalue, hneq⟩ := hni
  let v := u - w
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hneq)
  have h0 : T.adjoint v = 0 := by
    simp only [v, map_sub, hvalue, sub_self]
  refine ⟨‖v‖⁻¹ • v, ?_, by simp [h0]⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv, inv_mul_cancel₀ hv.ne']

/-- Dividing by the maximum coordinate scales a unit row by at most the dimension. -/
private theorem targetChart_normalize {d : ℕ} (hd : 0 < d) {ι : Type*}
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (col : ι → EuclideanSpace ℝ (Fin d))
    (hcol : ∀ j, |inner ℝ v (col j)| ≤ τ) :
    ∃ normal : Fin d → ℝ, (∀ i, |normal i| ≤ 1) ∧ (∃ i, |normal i| = 1) ∧
      ∀ j, |∑ i, normal i * (col j) i| ≤ (d : ℝ) * τ := by
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin d => |v i|) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let M := |v imax|
  have hMv (i : Fin d) : |v i| ≤ M := hmax i (Finset.mem_univ i)
  have hMnorm : ‖WithLp.ofLp v‖ ≤ M := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    fun i => by simpa only [Real.norm_eq_abs] using hMv i
  have hdim : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  have hprod : 1 ≤ (d : ℝ) * M := by
    calc
      1 = ‖WithLp.toLp 2 (WithLp.ofLp v)‖ := by rw [WithLp.toLp_ofLp, hv]
      _ ≤ Real.sqrt (d : ℝ) * ‖WithLp.ofLp v‖ := norm_toLp_two_le _
      _ ≤ (d : ℝ) * M :=
        mul_le_mul (Real.sqrt_le_self_iff.mpr (Or.inr hdim)) hMnorm (norm_nonneg _)
          (Nat.cast_nonneg _)
  have hM : 0 < M := by
    by_contra hn
    have hm := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) (le_of_not_gt hn)
    linarith
  refine ⟨fun i => v i / M, ?_, ⟨imax, ?_⟩, ?_⟩
  · intro i
    rw [abs_div, abs_of_pos hM]
    exact (div_le_one₀ hM).mpr (hMv i)
  · rw [abs_div, abs_of_pos hM]
    exact div_self hM.ne'
  · intro j
    have he : (∑ i, v i / M * (col j) i) = inner ℝ v (col j) / M := by
      rw [PiLp.inner_apply, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.inner_apply]
      ring
    rw [he, abs_div, abs_of_pos hM]
    calc
      _ ≤ τ / M := div_le_div_of_nonneg_right (hcol j) hM.le
      _ ≤ d * τ := by
        apply (div_le_iff₀ hM).mpr
        calc
          τ = 1 * τ := (one_mul _).symm
          _ ≤ ((d : ℝ) * M) * τ := mul_le_mul_of_nonneg_right hprod hτ
          _ = _ := by ring

/-- A restricted derivative on a radial face has an exact left normal. -/
theorem targetChart_faceNormal {d : ℕ} {ι : Type*} [Fintype ι] (hd : Fintype.card ι < d)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin d))
    (col : ι → EuclideanSpace ℝ ι) :
    ∃ normal : Fin d → ℝ, (∀ i, |normal i| ≤ 1) ∧ (∃ i, |normal i| = 1) ∧
      ∀ j, ∑ i, normal i * (T (col j)) i = 0 := by
  obtain ⟨v, hv, hTv⟩ := exists_unit_adjoint_null hd T
  have h (j : ι) : |inner ℝ v ((T ∘ col) j)| ≤ 0 := by
    simp only [Function.comp_apply, ← T.adjoint_inner_left, hTv, inner_zero_left, abs_zero, le_refl]
  obtain ⟨normal, hn, hm, hc⟩ := targetChart_normalize
    (by omega : 0 < d) v hv le_rfl (T ∘ col) h
  exact ⟨normal, hn, hm, fun j =>
    abs_nonpos_iff.mp (by simpa only [mul_zero, Function.comp_apply] using hc j)⟩

end Sandwich
