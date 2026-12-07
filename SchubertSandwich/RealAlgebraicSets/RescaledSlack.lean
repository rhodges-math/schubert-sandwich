import SchubertSandwich.RealAlgebraicSets.NormalizedPolynomialLift

/-! # A sum of squares with a common scale for the slack variables -/

noncomputable section

namespace RealAlgebraicSets

open MvPolynomial Set PolynomialSystems
open scoped BigOperators

variable {σ ι κ : Type*}

/-- Replace each weak inequality by a square equation with the same scale on each slack. -/
def rescaledSlackPolynomial [Fintype ι] [Fintype κ]
    (H : ι → MvPolynomial σ ℝ) (G : κ → MvPolynomial σ ℝ) (scale : ℝ) :
    MvPolynomial (σ ⊕ κ) ℝ :=
  (∑ i, (rename Sum.inl (H i)) ^ 2) +
    ∑ j, (rename Sum.inl (G j) - (C scale * X (.inr j)) ^ 2) ^ 2

/-- Vanishing of the sum of squares enforces every equality and every slack equation. -/
theorem rescaledSlackPolynomial_zero [Fintype ι] [Fintype κ]
    (H : ι → MvPolynomial σ ℝ) (G : κ → MvPolynomial σ ℝ) (scale : ℝ)
    (z : σ ⊕ κ → ℝ) :
    aeval z (rescaledSlackPolynomial H G scale) = 0 ↔
      (∀ i, aeval (z ∘ Sum.inl) (H i) = 0) ∧
      ∀ j, aeval (z ∘ Sum.inl) (G j) = (scale * z (.inr j)) ^ 2 := by
  simp only [rescaledSlackPolynomial, map_add, map_sum, map_pow, map_sub, map_mul,
    aeval_rename, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
  rw [add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), Finset.mem_univ,
    forall_const, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), sub_eq_zero]

/-- The degree at most doubles when nonnegative constraints are written with squared slacks. -/
theorem rescaledSlackPolynomial_degree [Fintype ι] [Fintype κ] {D : ℕ} (hD : 2 ≤ D)
    (H : ι → MvPolynomial σ ℝ) (G : κ → MvPolynomial σ ℝ) (scale : ℝ)
    (hH : ∀ i, (H i).totalDegree ≤ D) (hG : ∀ j, (G j).totalDegree ≤ D) :
    (rescaledSlackPolynomial H G scale).totalDegree ≤ 2 * D := by
  unfold rescaledSlackPolynomial
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2
      ((totalDegree_rename_le _ _).trans (hH i)))
  · apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_pow _ _).trans
    apply Nat.mul_le_mul_left
    apply (totalDegree_sub _ _).trans
    apply max_le ((totalDegree_rename_le _ _).trans (hG i))
    have hb : (C scale * X (Sum.inr i) : MvPolynomial (σ ⊕ κ) ℝ).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simp)
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left 2 hb).trans hD)

/-- One common scale suffices for the slacks over a compact set. -/
theorem exists_commonSlackScale [Fintype σ] [Fintype κ]
    (G : κ → MvPolynomial σ ℝ) {K : Set (σ → ℝ)} (hK : IsCompact K) :
    ∃ scale ≥ (1 : ℝ), ∀ x ∈ K, ∀ j, aeval x (G j) ≤ scale ^ 2 := by
  classical
  have hbound (j : κ) : ∃ M : ℝ, ∀ x ∈ K, ‖aeval x (G j)‖ ≤ M :=
    hK.exists_bound_of_continuousOn
      (continuous_iff_continuousAt.mpr fun x =>
        (aeval_hasStrictFDerivAt (G j) x).continuousAt).continuousOn
  choose M hM using hbound
  let scale : ℝ := 1 + ∑ j, |M j|
  have hs : 1 ≤ scale := by
    dsimp only [scale]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨scale, hs, fun x hx j => ?_⟩
  have h := hM j x hx
  rw [Real.norm_eq_abs] at h
  have hj : |M j| ≤ ∑ k : κ, |M k| :=
    Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hjs : |M j| ≤ scale := by dsimp only [scale]; linarith
  have hsq : scale ≤ scale ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (zero_le_one.trans hs)]
  exact (le_abs_self _).trans (h.trans ((le_abs_self _).trans (hjs.trans hsq)))

/-- Forgetting the slack coordinates recovers the weak system, and bounded
original coordinates and inequalities give a zero set inside the unit box. -/
theorem rescaledSlackPolynomial_lift [Fintype ι] [Fintype κ]
    (H : ι → MvPolynomial σ ℝ) (G : κ → MvPolynomial σ ℝ) {scale : ℝ}
    (hs : 1 ≤ scale) (hbox : ∀ x ∈ weakZeroSet H G, ∀ i, |x i| ≤ 1)
    (hscale : ∀ x ∈ weakZeroSet H G, ∀ j, aeval x (G j) ≤ scale ^ 2) :
    (∀ z : σ ⊕ κ → ℝ, aeval z (rescaledSlackPolynomial H G scale) = 0 →
      ∀ i, |z i| ≤ 1) ∧
    (fun z : σ ⊕ κ → ℝ => z ∘ Sum.inl) '' {z | aeval z
      (rescaledSlackPolynomial H G scale) = 0} = weakZeroSet H G := by
  have hpos : 0 < scale := zero_lt_one.trans_le hs
  have hweak (z : σ ⊕ κ → ℝ) (hz : aeval z (rescaledSlackPolynomial H G scale) = 0) :
      z ∘ Sum.inl ∈ weakZeroSet H G := by
    obtain ⟨heq, hsq⟩ := (rescaledSlackPolynomial_zero H G scale z).mp hz
    exact ⟨heq, fun j => (hsq j).symm ▸ sq_nonneg _⟩
  refine ⟨?_, ?_⟩
  · intro z hz i
    cases i with
    | inl i => exact hbox _ (hweak z hz) i
    | inr j =>
      have h := hscale _ (hweak z hz) j
      rw [((rescaledSlackPolynomial_zero H G scale z).mp hz).2 j, mul_pow] at h
      have ht : (z (.inr j)) ^ 2 ≤ 1 := by
        apply le_of_mul_le_mul_left (a := scale ^ 2)
        · simpa only [mul_one] using h
        · positivity
      exact (sq_le_one_iff_abs_le_one _).mp ht
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hweak z hz
    · intro hx
      let z := Sum.elim x (fun j => Real.sqrt (aeval x (G j)) / scale)
      have hz : z ∘ Sum.inl = x := rfl
      refine ⟨z, (rescaledSlackPolynomial_zero H G scale z).mpr ⟨hz.symm ▸ hx.1, ?_⟩, hz⟩
      intro j
      rw [hz]
      change aeval x (G j) = (scale * (Real.sqrt (aeval x (G j)) / scale)) ^ 2
      rw [mul_comm scale, div_mul_cancel₀ _ hpos.ne', Real.sq_sqrt (hx.2 j)]

end RealAlgebraicSets
