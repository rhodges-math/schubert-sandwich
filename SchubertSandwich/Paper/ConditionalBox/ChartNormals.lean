import SchubertSandwich.Paper.ConditionalTargetChartRows

/-! # Unit infinity normals and the two chart derivative conditions -/

noncomputable section

namespace Sandwich

open ConditionalCounting CompactIncidence
open scoped RealInnerProductSpace

/-- Entry of the left derivative row in the free chart coordinate `j`. -/
def chartNormalEntry {ι : Type*} [DecidableEq ι] {d : ℕ}
    (f : (ι → ℝ) → Fin d → ℝ) (x : ι → ℝ) (η : Fin d → ℝ) (j : ι) : ℝ :=
  ∑ i, η i * (fderiv ℝ f x (Pi.single j 1)) i

/-- An admissible normal has unit infinity norm. The full chart has the
square-root dimension bound, and a radial face has an exact null row. -/
def TargetChart.AdmissibleNormal {n : ℕ} (c : TargetChart n) [DecidableEq c.Free]
    (f : (c.Free → ℝ) → Fin (2 * (n * n)) → ℝ) (x : c.Free → ℝ)
    (τ : ℝ) (η : Fin (2 * (n * n)) → ℝ) : Prop :=
  ‖η‖ = 1 ∧ match c.face with
    | none => ∀ j, |chartNormalEntry f x η j| ≤ Real.sqrt (↑(2 * (n * n)) : ℝ) * τ
    | some _ => ∀ j, chartNormalEntry f x η j = 0

/-- Infinity norm one means every coordinate is bounded in absolute value
by one and some coordinate attains one. -/
theorem targetNormal_norm_eq_one_iff {d : ℕ} (η : Fin d → ℝ) :
    ‖η‖ = 1 ↔ (∀ i, |η i| ≤ 1) ∧ ∃ i, |η i| = 1 := by
  constructor
  · intro h
    have hle (i : Fin d) : |η i| ≤ 1 := by
      rw [← Real.norm_eq_abs, ← h]
      exact norm_le_pi_norm η i
    refine ⟨hle, ?_⟩
    by_contra hn
    have hlt : ‖η‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_ne (hle i) fun he => hn ⟨i, he⟩
    exact hlt.ne h
  · rintro ⟨hle, i, hi⟩
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      rw [Real.norm_eq_abs]
      exact hle j
    · rw [← hi, ← Real.norm_eq_abs]
      exact norm_le_pi_norm η i

/-- The square-root dimension bound is at most the dimension bound. -/
theorem chartNormal_sqrt_mul_le {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    Real.sqrt (d : ℝ) * τ ≤ (d : ℝ) * τ := by
  apply mul_le_mul_of_nonneg_right _ hτ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  exact Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast Nat.succ_le_of_lt hd))

/-- The full-chart condition gives the two bounds on the infinity norm
of the left derivative row in (6.12). -/
theorem TargetChart.AdmissibleNormal.full_norm {n : ℕ} (c : TargetChart n)
    [Fintype c.Free] [DecidableEq c.Free] (hface : c.face = none)
    {f : (c.Free → ℝ) → Fin (2 * (n * n)) → ℝ} {x : c.Free → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) {η : Fin (2 * (n * n)) → ℝ}
    (h : c.AdmissibleNormal f x τ η) :
    ‖η‖ = 1 ∧
      ‖chartNormalEntry f x η‖ ≤ Real.sqrt (↑(2 * (n * n)) : ℝ) * τ ∧
      Real.sqrt (↑(2 * (n * n)) : ℝ) * τ ≤ (↑(2 * (n * n)) : ℝ) * τ := by
  rcases h with ⟨hn, h⟩
  rw [hface] at h
  refine ⟨hn, (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_, chartNormal_sqrt_mul_le hτ⟩
  intro j
  rw [Real.norm_eq_abs]
  exact h j

/-- The left derivative row on a radial face is zero, as in (6.13). -/
theorem TargetChart.AdmissibleNormal.face_zero {n : ℕ} (c : TargetChart n)
    [DecidableEq c.Free] {face} (hface : c.face = some face)
    {f : (c.Free → ℝ) → Fin (2 * (n * n)) → ℝ} {x : c.Free → ℝ}
    {τ : ℝ} {η : Fin (2 * (n * n)) → ℝ} (h : c.AdmissibleNormal f x τ η) :
    ‖η‖ = 1 ∧ chartNormalEntry f x η = 0 := by
  rcases h with ⟨hn, h⟩
  rw [hface] at h
  exact ⟨hn, funext h⟩

/-- Either exact chart condition implies the coarse uniform estimate used in
the differential inequality along a slab path. -/
theorem TargetChart.AdmissibleNormal.chartNormal {n : ℕ} (c : TargetChart n)
    [DecidableEq c.Free] {f : (c.Free → ℝ) → Fin (2 * (n * n)) → ℝ} {x : c.Free → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) {η : Fin (2 * (n * n)) → ℝ} (h : c.AdmissibleNormal f x τ η) :
    chartNormal f x τ η := by
  rcases h with ⟨hn, h⟩
  obtain ⟨hle, hmax⟩ := (targetNormal_norm_eq_one_iff η).mp hn
  refine ⟨hle, hmax, fun j => ?_⟩
  change |chartNormalEntry f x η j| ≤ _
  cases hc : c.face with
  | none =>
    rw [hc] at h
    exact (h j).trans (chartNormal_sqrt_mul_le hτ)
  | some face =>
    rw [hc] at h
    rw [h j, abs_zero]
    positivity

private theorem targetChart_normalize_sqrt {d : ℕ} (hd : 0 < d) {ι : Type*}
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (col : ι → EuclideanSpace ℝ (Fin d))
    (hcol : ∀ j, |inner ℝ v (col j)| ≤ τ) :
    ∃ η : Fin d → ℝ, ‖η‖ = 1 ∧ ∀ j, |∑ i, η i * (col j) i| ≤ Real.sqrt (d : ℝ) * τ := by
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin d => |v i|) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let M := |v imax|
  have hMv (i : Fin d) : |v i| ≤ M := hmax i (Finset.mem_univ i)
  have hMnorm : ‖WithLp.ofLp v‖ ≤ M := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    fun i => by simpa only [Real.norm_eq_abs] using hMv i
  have hprod : 1 ≤ Real.sqrt (d : ℝ) * M := by
    calc
      1 = ‖WithLp.toLp 2 (WithLp.ofLp v)‖ := by rw [WithLp.toLp_ofLp, hv]
      _ ≤ Real.sqrt (d : ℝ) * ‖WithLp.ofLp v‖ := norm_toLp_two_le _
      _ ≤ Real.sqrt (d : ℝ) * M := mul_le_mul_of_nonneg_left hMnorm (Real.sqrt_nonneg _)
  have hM : 0 < M := by
    by_contra hn
    have hm := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (d : ℝ)) (le_of_not_gt hn)
    linarith
  let η : Fin d → ℝ := fun i => v i / M
  refine ⟨η, (targetNormal_norm_eq_one_iff η).2 ⟨?_, ⟨imax, ?_⟩⟩, ?_⟩
  · intro i
    change |v i / M| ≤ 1
    rw [abs_div, abs_of_pos hM]
    exact (div_le_one₀ hM).mpr (hMv i)
  · change |v imax / M| = 1
    rw [abs_div, abs_of_pos hM]
    exact div_self hM.ne'
  · intro j
    have he : (∑ i, η i * (col j) i) = inner ℝ v (col j) / M := by
      rw [PiLp.inner_apply, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.inner_apply]
      unfold η
      ring
    rw [he, abs_div, abs_of_pos hM]
    calc
      _ ≤ τ / M := div_le_div_of_nonneg_right (hcol j) hM.le
      _ ≤ Real.sqrt (d : ℝ) * τ := by
        apply (div_le_iff₀ hM).mpr
        calc
          τ = 1 * τ := (one_mul _).symm
          _ ≤ (Real.sqrt (d : ℝ) * M) * τ := mul_le_mul_of_nonneg_right hprod hτ
          _ = _ := by ring

/-- Scale a least-singular left vector to unit infinity norm before contracting
with the derivative columns of the chart. -/
theorem targetChart_leftNormal_sqrt {d : ℕ} (hd : 0 < d) {ι : Type*}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {τ : ℝ}
    (hA : NearSingular A τ) (col : ι → EuclideanSpace ℝ (Fin d))
    (hcol : ∀ j, ‖col j‖ ≤ 1) :
    ∃ η : Fin d → ℝ, ‖η‖ = 1 ∧
      ∀ j, |∑ i, η i * (A (col j)) i| ≤ Real.sqrt (d : ℝ) * τ := by
  obtain ⟨v, hv, hAv⟩ := hA.adjoint
  refine targetChart_normalize_sqrt hd v hv ((norm_nonneg _).trans hAv) (A ∘ col) fun j => ?_
  simp only [Function.comp_apply, ← A.adjoint_inner_left]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hcol j)).trans hAv)

end Sandwich
