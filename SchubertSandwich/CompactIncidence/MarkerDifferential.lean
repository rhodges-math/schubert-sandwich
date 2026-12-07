import SchubertSandwich.CompactIncidence.BranchTrace
import SchubertSandwich.CompactIncidence.IncidenceDifferentialBounds
import SchubertSandwich.CompactIncidence.TargetSmoothness

/-! # Differential bounds for the branch marker

The global unitary trace identity turns both marker derivatives into real traces of
matrix derivatives. No quadratic derivative loss accumulates in this expression.
-/

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

private theorem fderiv_affine_realTrace_pair {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Matrix (Fin n) (Fin n) ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (C : ℝ) (v : E) :
    fderiv ℝ (fun y => C - 2 * realTraceCLM (f y) - 2 * realTraceCLM (g y)) x v =
      -(2 * realTraceCLM (fderiv ℝ f x v)) - 2 * realTraceCLM (fderiv ℝ g x v) := by
  have h₁ : HasFDerivAt (fun y => realTraceCLM (f y))
      (realTraceCLM.comp (fderiv ℝ f x)) x := by
    exact realTraceCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have h₂ : HasFDerivAt (fun y => realTraceCLM (g y))
      (realTraceCLM.comp (fderiv ℝ g x)) x := by
    exact realTraceCLM.hasFDerivAt.comp x hg.hasFDerivAt
  have h := ((hasFDerivAt_const C x).fun_sub (h₁.fun_const_smul (2 : ℝ))).fun_sub
    (h₂.fun_const_smul (2 : ℝ))
  have heq := congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv
  simpa only [smul_eq_mul, sub_apply, zero_apply, smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply, zero_sub] using heq

/-- The first marker differential is a linear combination of the two matrix differentials. -/
theorem fderiv_branchMarker_apply {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x v : Fin words.dimension → ℝ) :
    fderiv ℝ (branchMarker ρ words) x v =
      -(2 * realTraceCLM (fderiv ℝ (fun y => (incidenceMap ρ words y).1) x v)) -
        2 * realTraceCLM (fderiv ℝ (fun y => (incidenceMap ρ words y).2) x v) := by
  have hfun : branchMarker ρ words = fun y =>
      4 * n - 2 * realTraceCLM (incidenceMap ρ words y).1 -
        2 * realTraceCLM (incidenceMap ρ words y).2 :=
    funext (branchMarker_eq_realTrace hρ words)
  rw [hfun]
  exact fderiv_affine_realTrace_pair
    ((contDiff_incidenceMap 1 ρ words).fst.differentiable (by norm_num) x)
    ((contDiff_incidenceMap 1 ρ words).snd.differentiable (by norm_num) x) _ v

/-- The second marker differential is the same real-trace combination of matrix Hessians. -/
theorem secondFDeriv_branchMarker_apply {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x v w : Fin words.dimension → ℝ) :
    fderiv ℝ (fderiv ℝ (branchMarker ρ words)) x v w =
      -(2 * realTraceCLM
        (fderiv ℝ (fderiv ℝ (fun y => (incidenceMap ρ words y).1)) x v w)) -
      2 * realTraceCLM
        (fderiv ℝ (fderiv ℝ (fun y => (incidenceMap ρ words y).2)) x v w) := by
  have hD₁ := (((contDiff_incidenceMap 2 ρ words).fst).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD₂ := (((contDiff_incidenceMap 2 ρ words).snd).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDp := ((contDiff_branchMarker 2 ρ words).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfun : (fun y => fderiv ℝ (branchMarker ρ words) y w) = fun y =>
      0 - 2 * realTraceCLM (fderiv ℝ (fun z => (incidenceMap ρ words z).1) y w) -
        2 * realTraceCLM (fderiv ℝ (fun z => (incidenceMap ρ words z).2) y w) := by
    funext y
    simpa only [zero_sub] using fderiv_branchMarker_apply hρ words y w
  rw [← RationalRotations.fderiv_eval_const_apply (hDp x) w v, hfun]
  have htrace := fderiv_affine_realTrace_pair
    (f := fun y => fderiv ℝ (fun z => (incidenceMap ρ words z).1) y w)
    (g := fun y => fderiv ℝ (fun z => (incidenceMap ρ words z).2) y w)
    (hD₁.clm_apply (differentiable_const w) x)
    (hD₂.clm_apply (differentiable_const w) x) 0 v
  exact htrace.trans (congrArg₂ (fun A B : Matrix (Fin n) (Fin n) ℂ =>
      -(2 * realTraceCLM A) - 2 * realTraceCLM B)
    (RationalRotations.fderiv_eval_const_apply (hD₁ x) w v)
    (RationalRotations.fderiv_eval_const_apply (hD₂ x) w v))

private theorem norm_realTrace_pair_le (A B : Matrix (Fin n) (Fin n) ℂ) (C : ℝ)
    (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C) :
    ‖-(2 * realTraceCLM A) - 2 * realTraceCLM B‖ ≤ 4 * n * C := by
  calc
    _ ≤ ‖-(2 * realTraceCLM A)‖ + ‖2 * realTraceCLM B‖ := norm_sub_le _ _
    _ = 2 * ‖realTraceCLM A‖ + 2 * ‖realTraceCLM B‖ := by
      simp only [norm_neg, norm_mul]; norm_num
    _ ≤ 2 * ((n : ℝ) * ‖A‖) + 2 * ((n : ℝ) * ‖B‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_realTraceCLM_le A) (by norm_num))
        (mul_le_mul_of_nonneg_left (norm_realTraceCLM_le B) (by norm_num))
    _ ≤ 2 * ((n : ℝ) * C) + 2 * ((n : ℝ) * C) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)) (by norm_num))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)) (by norm_num))
    _ = _ := by ring

/-- The branch marker has global first Euclidean differential bound `80 n sqrt(d)`. -/
theorem norm_fderiv_branchMarker_euclidean_le {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x v : Fin words.dimension → ℝ) :
    ‖fderiv ℝ (branchMarker ρ words) x v‖ ≤
      80 * n * Real.sqrt words.dimension * Real.sqrt (∑ i, v i ^ 2) := by
  rw [fderiv_branchMarker_apply hρ words x v]
  exact (norm_realTrace_pair_le _ _ _
    (incidenceMap.fst_euclidean_bound hρ words x v)
    (incidenceMap.snd_euclidean_bound hρ words x v)).trans_eq (by ring)

/-- The branch marker has global second Euclidean differential bound `1600 n d`. -/
theorem branchMarker.second_euclidean_bound {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x v w : Fin words.dimension → ℝ) :
    ‖fderiv ℝ (fderiv ℝ (branchMarker ρ words)) x v w‖ ≤
      1600 * n * words.dimension *
        Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (∑ i, w i ^ 2) := by
  rw [secondFDeriv_branchMarker_apply hρ words x v w]
  exact (norm_realTrace_pair_le _ _ _
    (incidenceMap.fst_second_euclidean_bound hρ words x v w)
    (incidenceMap.snd_second_euclidean_bound hρ words x v w)).trans_eq (by ring)

end CompactIncidence
