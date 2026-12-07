import SchubertSandwich.CompactIncidence.UnitaryBranchSpectrum
import SchubertSandwich.CompactIncidence.TargetBox
import SchubertSandwich.CompactIncidence.TargetNorms

/-! # Separation of unitary branches

A unitary matrix with small imaginary Hermitian part and nonpositive real-part
eigenvalue lies far from the identity. The proof uses its Hermitian spectrum.
-/

namespace CompactIncidence

open AnalyticNullSets Matrix Unitary Set
open scoped Classical Matrix.Norms.Frobenius ComplexOrder Pointwise

variable {n : ℕ}

/-- A small imaginary input pair bounds each individual imaginary norm. -/
theorem imaginary_pair_norm_lt {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ}
    (hsmall : ‖imaginaryHermitian G₁‖ ^ 2 + ‖imaginaryHermitian G₂‖ ^ 2 <
      (1 / 20 : ℝ) ^ 2) :
    ‖imaginaryHermitian G₁‖ < 1 / 20 ∧ ‖imaginaryHermitian G₂‖ < 1 / 20 := by
  have hsq₁ : ‖imaginaryHermitian G₁‖ ^ 2 < (1 / 20 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ‖imaginaryHermitian G₂‖]
  have hsq₂ : ‖imaginaryHermitian G₂‖ ^ 2 < (1 / 20 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ‖imaginaryHermitian G₁‖]
  exact ⟨(sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 20)).mp hsq₁,
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 20)).mp hsq₂⟩

/-- One common eigenvector on the nonpositive branch contributes more than 3.9. -/
theorem unitary_wrong_branch_distance {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G ∈ Matrix.unitaryGroup (Fin n) ℂ) (hsmall : ‖imaginaryHermitian G‖ < 1 / 20)
    (hnot : ¬ (realHermitian G).PosDef) : (39 / 10 : ℝ) < squaredIdentityDistance G := by
  obtain ⟨s, lam, hs, hsign, hnorm, hdist⟩ := unitaryBranchSpectrum_spec hG
  obtain ⟨i, hi⟩ := not_forall.mp (fun h => hnot (hsign.mpr h))
  have hsneg : s i ≤ 0 := le_of_not_gt hi
  have hbound : lam i ^ 2 ≤ ‖imaginaryHermitian G‖ ^ 2 := by
    rw [hnorm]
    exact Finset.single_le_sum (f := fun j => lam j ^ 2) (fun j _ => sq_nonneg (lam j))
      (Finset.mem_univ i)
  have hsmallSq := (sq_lt_sq₀ (norm_nonneg (imaginaryHermitian G))
    (by norm_num : (0 : ℝ) ≤ 1 / 20)).mpr hsmall
  have hsroot : Real.sqrt (1 - lam i ^ 2) = -s i := by
    have heq : 1 - lam i ^ 2 = (-s i) ^ 2 := by linarith [hs i]
    rw [heq, Real.sqrt_sq (neg_nonneg.mpr hsneg)]
  have hroot : (19 / 20 : ℝ) < Real.sqrt (1 - lam i ^ 2) := by
    apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 19 / 20) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by linarith)]
    linarith
  rw [hdist]
  calc
    _ < 2 * (1 - s i) := by linarith [hroot.trans_eq hsroot]
    _ ≤ _ := Finset.single_le_sum (f := fun j : Fin n => 2 * (1 - s j))
      (fun j _ => by nlinarith [hs j, sq_nonneg (lam j)])
      (Finset.mem_univ i)

/-- A unitary pair with a nonpositive real branch has total squared distance above 3.9. -/
theorem unitary_pair_wrong_distance {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ}
    (hG₁ : G₁ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hG₂ : G₂ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hsmall : ‖imaginaryHermitian G₁‖ ^ 2 + ‖imaginaryHermitian G₂‖ ^ 2 <
      (1 / 20 : ℝ) ^ 2)
    (hnot : ¬ ((realHermitian G₁).PosDef ∧ (realHermitian G₂).PosDef)) :
    (39 / 10 : ℝ) < squaredIdentityDistance G₁ + squaredIdentityDistance G₂ := by
  obtain ⟨hsmall₁, hsmall₂⟩ := imaginary_pair_norm_lt hsmall
  rcases not_and_or.mp hnot with hnot₁ | hnot₂
  · exact lt_add_of_lt_of_nonneg (unitary_wrong_branch_distance hG₁ hsmall₁ hnot₁)
      (squaredIdentityDistance_nonneg G₂)
  · exact lt_add_of_nonneg_of_lt (squaredIdentityDistance_nonneg G₁)
      (unitary_wrong_branch_distance hG₂ hsmall₂ hnot₂)

/-- Positive Hermitian real parts and small imaginary parts place the
unitary pair close to the identity. -/
theorem unitary_pair_positive_distance {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ}
    (hG₁ : G₁ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hG₂ : G₂ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hsmall : ‖imaginaryHermitian G₁‖ ^ 2 + ‖imaginaryHermitian G₂‖ ^ 2 <
      (1 / 20 : ℝ) ^ 2)
    (hpositive : (realHermitian G₁).PosDef ∧ (realHermitian G₂).PosDef) :
    squaredIdentityDistance G₁ + squaredIdentityDistance G₂ < (1 / 200 : ℝ) := by
  have nonnegBound {G : Matrix (Fin n) (Fin n) ℂ}
      (hG : G ∈ Matrix.unitaryGroup (Fin n) ℂ) (hpos : (realHermitian G).PosDef) :
      squaredIdentityDistance G ≤ 2 * ‖imaginaryHermitian G‖ ^ 2 := by
    obtain ⟨s, lam, hs, hsign, hnorm, hdist⟩ := unitaryBranchSpectrum_spec hG
    rw [hdist, hnorm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hsi := hsign.mp hpos i
    have hsq : s i ^ 2 = 1 - lam i ^ 2 := by linarith [hs i]
    have hroot : Real.sqrt (1 - lam i ^ 2) = s i := by rw [← hsq, Real.sqrt_sq hsi.le]
    have hlam : lam i ^ 2 ≤ 1 := by linarith [hs i, sq_nonneg (s i)]
    rw [← hroot]
    exact mul_le_mul_of_nonneg_left (sqrt_deficit_le (sq_nonneg _) hlam) (by norm_num)
  have hleft := nonnegBound hG₁ hpositive.1
  have hright := nonnegBound hG₂ hpositive.2
  nlinarith

/-- A unitary pair with small imaginary parts lies on one side of the branch marker gap. -/
theorem unitary_pair_branch_dichotomy {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ}
    (hG₁ : G₁ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hG₂ : G₂ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hsmall : ‖imaginaryHermitian G₁‖ ^ 2 + ‖imaginaryHermitian G₂‖ ^ 2 <
      (1 / 20 : ℝ) ^ 2) :
    squaredIdentityDistance G₁ + squaredIdentityDistance G₂ < (1 / 200 : ℝ) ∨
      (39 / 10 : ℝ) < squaredIdentityDistance G₁ + squaredIdentityDistance G₂ := by
  by_cases hpositive : (realHermitian G₁).PosDef ∧ (realHermitian G₂).PosDef
  · exact Or.inl (unitary_pair_positive_distance hG₁ hG₂ hsmall hpositive)
  · exact Or.inr (unitary_pair_wrong_distance hG₁ hG₂ hsmall hpositive)

/-- The Frobenius norm of the recovered Hermitian pair is bounded by its Euclidean
coordinate norm and then by the Euclidean radius of the enlarged box. -/
theorem targetBox_hermitianPair_bound (hn : 0 < n)
    {t : Fin (2 * (n * n)) → ℝ}
    (hnear : Metric.infDist (WithLp.toLp 2 t) (WithLp.toLp 2 '' targetBox n) ≤ 1 / 100) :
    Real.sqrt (‖targetHermitian t 0‖ ^ 2 + ‖targetHermitian t 1‖ ^ 2) ≤
      Real.sqrt 2 * ‖WithLp.toLp 2 t‖ ∧
    Real.sqrt 2 * ‖WithLp.toLp 2 t‖ ≤
      Real.sqrt 2 * (Real.sqrt (2 * ((n : ℝ) * n)) * beta n + 1 / 100) ∧
    Real.sqrt 2 * (Real.sqrt (2 * ((n : ℝ) * n)) * beta n + 1 / 100) <
      (1 / 20 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
    exact targetHermitian_norm_sq_le t
  · exact mul_le_mul_of_nonneg_left
      ((norm_le_targetBox_radius_add_infDist t).trans (add_le_add_right hnear _))
      (Real.sqrt_nonneg _)
  · have hnreal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hs : Real.sqrt (2 * ((n : ℝ) * n)) = Real.sqrt 2 * n := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← pow_two,
        Real.sqrt_sq hnreal.le]
    rw [hs]
    have hmul := mul_le_mul_of_nonneg_left (beta_le hn) (by positivity :
      0 ≤ Real.sqrt 2 * n)
    have hscale : Real.sqrt 2 * n * (1 / (100 * n)) = Real.sqrt 2 / 100 := by
      field_simp
    rw [hscale] at hmul
    calc
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 / 100 + 1 / 100) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hmul _) (Real.sqrt_nonneg _)
      _ < _ := by
        have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        have hr := Real.sqrt_nonneg 2
        nlinarith

/-- The stated Euclidean neighborhood of the target box gives a small imaginary pair. -/
theorem targetBox_near_imaginary_small {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ}
    (hn : 0 < n)
    (hnear : Metric.infDist (WithLp.toLp 2 (targetCoords (G₁, G₂)))
      (WithLp.toLp 2 '' targetBox n) ≤ 1 / 100) :
    ‖imaginaryHermitian G₁‖ ^ 2 + ‖imaginaryHermitian G₂‖ ^ 2 < (1 / 20 : ℝ) ^ 2 := by
  obtain ⟨hpair, hcoord, hmargin⟩ := targetBox_hermitianPair_bound hn hnear
  have hs := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 20)).mpr
    (hpair.trans_lt (hcoord.trans_lt hmargin))
  rw [Real.sq_sqrt (by positivity), targetHermitian_first, targetHermitian_second] at hs
  exact hs

/-- A unitary pair near the target box satisfies the numerical branch alternative. -/
theorem targetBox_branch_alternative {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ}
    (hn : 0 < n) (hG₁ : G₁ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hG₂ : G₂ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hnear : Metric.infDist (WithLp.toLp 2 (targetCoords (G₁, G₂)))
      (WithLp.toLp 2 '' targetBox n) ≤ 1 / 100) :
    squaredIdentityDistance G₁ + squaredIdentityDistance G₂ < (1 / 200 : ℝ) ∨
      (39 / 10 : ℝ) < squaredIdentityDistance G₁ + squaredIdentityDistance G₂ :=
  unitary_pair_branch_dichotomy hG₁ hG₂ (targetBox_near_imaginary_small hn hnear)


end CompactIncidence
