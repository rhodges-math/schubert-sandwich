import SchubertSandwich.RealAlgebraicSets.HeightComponentBound
import Mathlib.Analysis.Real.Sqrt

/-! # Compact polynomial sublevels with a component bound

A small positive quadratic perturbation and a small transverse tilt produce
bounded sublevels containing prescribed zeros. The level and tilt vary in
an open box, so they can be chosen to make all height roots simple.
-/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems
open scoped Classical

variable {σ : Type*} [Fintype σ]

private noncomputable def quadPerturb (f : MvPolynomial σ ℝ) (δ : ℝ) :
    MvPolynomial σ ℝ :=
  f + C δ * ∑ j : σ, X j ^ 2

private theorem aeval_quadPerturb (f : MvPolynomial σ ℝ) (δ : ℝ) (x : σ → ℝ) :
    aeval x (quadPerturb f δ) = aeval x f + δ * ∑ j, x j ^ 2 := by
  simp [quadPerturb]

private theorem quadPerturb_degree_le {f : MvPolynomial σ ℝ} {D : ℕ}
    (hf : f.totalDegree ≤ D) (hD : 2 ≤ D) (δ : ℝ) :
    (quadPerturb f δ).totalDegree ≤ D := by
  refine (totalDegree_add _ _).trans (max_le hf ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  simpa only [totalDegree_X_pow] using hD

private theorem norm_sq_le_sum_sq (x : σ → ℝ) : ‖x‖ ^ 2 ≤ ∑ j, x j ^ 2 := by
  have hsum : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (Real.le_sqrt (norm_nonneg _) hsum).mp ?_
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro j
  rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hsum, sq_abs]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)

private theorem sum_sq_le_of_norm_le {x : σ → ℝ} {R : ℝ} (hR : ‖x‖ ≤ R) :
    ∑ j, x j ^ 2 ≤ (Fintype.card σ : ℝ) * R ^ 2 := by
  calc
    ∑ j, x j ^ 2 ≤ ∑ _j : σ, R ^ 2 := Finset.sum_le_sum fun j _ =>
      (sq_le_sq.mpr (by
        rw [abs_of_nonneg ((norm_nonneg x).trans hR)]
        exact (norm_le_pi_norm x j).trans hR))
    _ = _ := by simp

private theorem abs_aeval_linearTilt_le {i : σ} {a x : σ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ j ≠ i, |a j| ≤ δ) :
    |aeval x (linearTilt i a)| ≤ δ * ((Fintype.card σ : ℝ) * ‖x‖) := by
  rw [aeval_linearTilt]
  calc
    |∑ j ∈ Finset.univ.erase i, a j * x j| ≤ ∑ j ∈ Finset.univ.erase i, |a j * x j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, δ * ‖x‖ := Finset.sum_le_sum fun j hj => by
      rw [abs_mul]
      exact mul_le_mul (ha j (Finset.ne_of_mem_erase hj)) (norm_le_pi_norm x j)
        (abs_nonneg _) hδ
    _ ≤ (Fintype.card σ : ℝ) * (δ * ‖x‖) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le)
        (mul_nonneg hδ (norm_nonneg _))
    _ = _ := by ring

private noncomputable def parameterBox (i : σ) (δ C : ℝ) : Set (σ → ℝ) :=
  Set.pi univ fun j => if j = i then Ioo (2 * δ * C) (3 * δ * C) else Ioo (-δ) δ

/-- The common radius and error constant for compact quadratic approximations of a bounded
sample. -/
noncomputable def quadraticApproximationBounds (σ : Type*) [Fintype σ] (R : ℝ) : ℝ × ℝ :=
  let m := (Fintype.card σ : ℝ)
  let C := m * (R + 1) ^ 2
  let K := 4 * C + 2 * m + 1
  (K, 3 * C + m * K)

/-- Positive quadratic perturbations admit compact sublevels containing every zero inside the
sample radius. Their component count is bounded by the number of simple height roots. -/
theorem exists_compact_quadratic_approximation (f : MvPolynomial σ ℝ)
    (hf : ∀ x : σ → ℝ, 0 ≤ aeval x f) (i : σ) {k : ℕ} (hdeg : f.totalDegree ≤ 2 * k)
    (hk : 0 < k) {δ R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) :
    ∃ S : Set (σ → ℝ), S ⊆ Metric.closedBall 0 (quadraticApproximationBounds σ R).1 ∧
      (∀ x ∈ S, aeval x f ≤ δ * (quadraticApproximationBounds σ R).2) ∧
      (∀ x : σ → ℝ, ‖x‖ ≤ R → aeval x f = 0 → x ∈ S) ∧
      ENat.card (ConnectedComponents S) ≤
        (↑(k * (2 * k - 1) ^ (Fintype.card σ - 1)) : ℕ∞) := by
  let g := quadPerturb f δ
  have : Nonempty σ := ⟨i⟩
  let m := (Fintype.card σ : ℝ)
  have hm : 0 < m := by
    dsimp only [m]
    exact_mod_cast Fintype.card_pos (α := σ)
  let C := m * (R + 1) ^ 2
  have hC : 0 < C := mul_pos hm (by positivity)
  let K := (quadraticApproximationBounds σ R).1
  have hK : K = 4 * C + 2 * m + 1 := rfl
  have hopen : IsOpen (parameterBox i δ C) := by
    apply isOpen_set_pi finite_univ
    intro j _
    split_ifs <;> exact isOpen_Ioo
  have hne : (parameterBox i δ C).Nonempty := by
    refine ⟨fun j => if j = i then (5 / 2 : ℝ) * δ * C else 0, ?_⟩
    intro j _
    by_cases hj : j = i
    · simp only [hj, ite_true, mem_Ioo]
      exact ⟨by linarith [mul_pos hδ hC], by linarith [mul_pos hδ hC]⟩
    · simp [hj, hδ]
  obtain ⟨a, ha, hsimple⟩ := exists_regular_heightParameters g i hopen hne
  have hai : a i ∈ Ioo (2 * δ * C) (3 * δ * C) := by
    simpa [parameterBox] using (mem_pi.mp ha i (mem_univ i))
  have ha' (j : σ) (hj : j ≠ i) : |a j| ≤ δ := by
    have hj' : a j ∈ Ioo (-δ) δ := by simpa [parameterBox, hj] using
      (mem_pi.mp ha j (mem_univ j))
    exact abs_le.mpr ⟨hj'.1.le, hj'.2.le⟩
  let Q := fun x : σ → ℝ => aeval x (g - linearTilt i a)
  let S := {x | Q x ≤ a i}
  have hQ (x : σ → ℝ) : Q x = aeval x f + δ * (∑ j, x j ^ 2) -
      aeval x (linearTilt i a) := by simp only [Q, g, map_sub, aeval_quadPerturb]
  have hbound : S ⊆ Metric.closedBall 0 K := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hqx : Q x ≤ a i := hx
    rw [hQ] at hqx
    have htilt := (le_abs_self (aeval x (linearTilt i a))).trans
      (abs_aeval_linearTilt_le hδ.le (x := x) ha')
    have hsquare := mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq x) hδ.le
    have hineq : δ * (‖x‖ ^ 2 - m * ‖x‖) ≤ 3 * δ * C := by
      change aeval x (linearTilt i a) ≤ δ * (m * ‖x‖) at htilt
      nlinarith [hf x, hai.2.le]
    by_contra! hl
    have hgt : m + 1 < ‖x‖ := by linarith [hK]
    have hmul : ‖x‖ ≤ ‖x‖ ^ 2 - m * ‖x‖ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hgt.le) (norm_nonneg x)]
    have hcontr := (mul_le_mul_of_nonneg_left hmul hδ.le).trans hineq
    exact (not_lt_of_ge (by linarith [hcontr] : δ * ‖x‖ ≤ δ * (3 * C)))
      (mul_lt_mul_of_pos_left (by linarith [hK, hl]) hδ)
  have hclosed : IsClosed S :=
    isClosed_le (continuous_iff_continuousAt.mpr fun x =>
      (aeval_hasStrictFDerivAt (g - linearTilt i a) x).hasFDerivAt.continuousAt) continuous_const
  have hcomp : IsCompact S := (isCompact_closedBall 0 K).of_isClosed_subset hclosed hbound
  refine ⟨S, hbound, ?_, ?_, components_le_of_regular_height g i a rfl hcomp
    (quadPerturb_degree_le hdeg (by omega) δ) hk hsimple⟩
  · intro x hx
    have hqx : Q x ≤ a i := hx
    rw [hQ] at hqx
    have hnorm : ‖x‖ ≤ K := by simpa only [Metric.mem_closedBall, dist_zero_right] using hbound hx
    have htilt := (le_abs_self (aeval x (linearTilt i a))).trans
      (abs_aeval_linearTilt_le hδ.le (x := x) ha')
    change aeval x (linearTilt i a) ≤ δ * (m * ‖x‖) at htilt
    have hmnorm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm hm.le) hδ.le
    have hsum : 0 ≤ δ * (∑ j, x j ^ 2) :=
      mul_nonneg hδ.le (Finset.sum_nonneg fun j _ => sq_nonneg (x j))
    change aeval x f ≤ δ * (3 * C + m * K)
    nlinarith [hai.2.le]
  · intro x hx hz
    change Q x ≤ a i
    rw [hQ, hz, zero_add]
    have hsquare := mul_le_mul_of_nonneg_left (sum_sq_le_of_norm_le hx) hδ.le
    have htilt := (neg_le_abs (aeval x (linearTilt i a))).trans
      (abs_aeval_linearTilt_le hδ.le (x := x) ha')
    change δ * (∑ j, x j ^ 2) ≤ δ * (m * R ^ 2) at hsquare
    change -aeval x (linearTilt i a) ≤ δ * (m * ‖x‖) at htilt
    have hmnorm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hm.le) hδ.le
    have hscale : m * R ^ 2 + m * R ≤ 2 * C := by
      dsimp only [C]
      nlinarith [mul_nonneg hm.le (sq_nonneg R), mul_nonneg hm.le (by linarith : 0 ≤ R)]
    have hlast := mul_le_mul_of_nonneg_left hscale hδ.le
    nlinarith [hai.1.le]

end RealAlgebraicSets
