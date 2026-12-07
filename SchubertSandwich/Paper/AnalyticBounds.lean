import SchubertSandwich.CompactIncidence.SchubertEuclideanBounds

/-! # Maximum-norm bounds for the evaluation and distance maps

Passing to Euclidean input coordinates costs a square-root dimension factor.
The Euclidean derivative estimates then control the ordinary coordinate maps.
-/

namespace Sandwich

open CompactIncidence Schubert.FinPermutation

private theorem supOperatorNorm_le_euclidean {d : ℕ}
    (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hB : ∀ x, B (WithLp.toLp 2 x) = WithLp.toLp 2 (A x)) :
    ‖A‖ ≤ Real.sqrt (d : ℝ) * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  calc
    ‖A x‖ ≤ ‖B (WithLp.toLp 2 x)‖ := by rw [hB]; exact norm_toLp_two_ge _
    _ ≤ ‖B‖ * ‖WithLp.toLp 2 x‖ := B.le_opNorm _
    _ ≤ ‖B‖ * (Real.sqrt (d : ℝ) * ‖x‖) :=
      mul_le_mul_of_nonneg_left (norm_toLp_two_le x) (norm_nonneg B)
    _ = _ := by ring

/-- The Euclidean lift transports the ordinary derivative by the coordinate equivalence. -/
theorem fderiv_toLp_two_apply {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {x : Fin d → ℝ} (hF : DifferentiableAt ℝ F x) (y : Fin d → ℝ) :
    fderiv ℝ (fun a : EuclideanSpace ℝ (Fin d) => WithLp.toLp 2 (F (WithLp.ofLp a)))
        (WithLp.toLp 2 x) (WithLp.toLp 2 y) = WithLp.toLp 2 (fderiv ℝ F x y) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hd : fderiv ℝ
      (fun a : EuclideanSpace ℝ (Fin d) => WithLp.toLp 2 (F (WithLp.ofLp a)))
      (WithLp.toLp 2 x) =
        L.symm.toContinuousLinearMap.comp ((fderiv ℝ F x).comp L.toContinuousLinearMap) :=
    (L.symm.toContinuousLinearMap.hasFDerivAt.comp _ (hF.hasFDerivAt.comp
      (WithLp.toLp 2 x) L.toContinuousLinearMap.hasFDerivAt)).fderiv
  rw [hd]
  rfl

/-- The lifted derivatives satisfy the common maximum-norm bound on all real representatives. -/
theorem analytic_bounds_global (n : ℕ) (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v)
    (x z : Fin (2 * (n * n)) → ℝ) :
    let K : ℝ := 10 ^ 6 * ((2 * (n * n) : ℕ) : ℝ) ^ 3
    ‖fderiv ℝ (schubertCoords u v w hb) x‖ ≤ K ∧
      ‖fderiv ℝ (schubertCoords u v w hb) x - fderiv ℝ (schubertCoords u v w hb) z‖ ≤
        K * ‖x - z‖ ∧
      |schubertBranchMarker u v w hb x - schubertBranchMarker u v w hb z| ≤
        K * ‖x - z‖ := by
  let d := 2 * (n * n)
  let F := schubertCoords u v w hb
  let M := schubertBranchMarker u v w hb
  let E := schubertEuclideanCoords u v w hb
  let K : ℝ := euclideanBound d
  let Kmax : ℝ := 10 ^ 6 * (d : ℝ) ^ 3
  let V := fun a : Fin d → ℝ => (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d))
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hsqrt : Real.sqrt (d : ℝ) ≤ d := by
    have hsq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      exact_mod_cast (show d ≤ d ^ 2 by simpa only [pow_two] using Nat.le_mul_self d)
    exact Real.sqrt_le_iff.mpr ⟨hd, hsq⟩
  have hK : (d : ℝ) * K = Kmax := by
    dsimp only [K, Kmax]
    rw [coe_euclideanBound]
    ring
  have hsK : Real.sqrt (d : ℝ) * K ≤ Kmax :=
    (mul_le_mul_of_nonneg_right hsqrt (NNReal.coe_nonneg _)).trans_eq hK
  have hdiff := (contDiff_schubertCoords 1 u v w hb).differentiable (by norm_num)
  have hD (a y : Fin d → ℝ) : fderiv ℝ E (V a) (V y) = V (fderiv ℝ F a y) :=
    fderiv_toLp_two_apply (hdiff a) y
  have hv : ‖V x - V z‖ ≤ Real.sqrt (d : ℝ) * ‖x - z‖ := norm_toLp_two_le (x - z)
  change ‖fderiv ℝ F x‖ ≤ Kmax ∧
    ‖fderiv ℝ F x - fderiv ℝ F z‖ ≤ Kmax * ‖x - z‖ ∧
    |M x - M z| ≤ Kmax * ‖x - z‖
  refine ⟨?_, ?_, ?_⟩
  · exact ((supOperatorNorm_le_euclidean _ _ (hD x)).trans
      (mul_le_mul_of_nonneg_left (schubertEucCoords_deriv_norm_le u v w hb (V x))
        (Real.sqrt_nonneg _))).trans hsK
  · have hop := supOperatorNorm_le_euclidean
        (fderiv ℝ F x - fderiv ℝ F z) (fderiv ℝ E (V x) - fderiv ℝ E (V z)) (by
          intro y
          change fderiv ℝ E (V x) (V y) - fderiv ℝ E (V z) (V y) = _
          rw [hD, hD]
          rfl)
    have hlip := (lipschitz_fderiv_schubertEucCoords u v w hb).dist_le_mul (V x) (V z)
    rw [dist_eq_norm, dist_eq_norm] at hlip
    calc
      _ ≤ Real.sqrt (d : ℝ) * ‖fderiv ℝ E (V x) - fderiv ℝ E (V z)‖ := hop
      _ ≤ Real.sqrt (d : ℝ) * (K * ‖V x - V z‖) :=
        mul_le_mul_of_nonneg_left hlip (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (d : ℝ) * (K * (Real.sqrt (d : ℝ) * ‖x - z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (NNReal.coe_nonneg _))
          (Real.sqrt_nonneg _)
      _ = (Real.sqrt (d : ℝ)) ^ 2 * K * ‖x - z‖ := by ring
      _ = _ := by rw [Real.sq_sqrt hd, hK]
  · have hlip := (lipschitz_schubertEucMarker u v w hb).dist_le_mul (V x) (V z)
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at hlip
    calc
      _ ≤ K * ‖V x - V z‖ := hlip
      _ ≤ K * (Real.sqrt (d : ℝ) * ‖x - z‖) :=
        mul_le_mul_of_nonneg_left hv (NNReal.coe_nonneg _)
      _ = (Real.sqrt (d : ℝ) * K) * ‖x - z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsK (norm_nonneg _)

/-- The derivative and squared distance satisfy the maximum-norm estimates on the source box. -/
theorem analytic_bounds (n : ℕ) (_hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v)
    (x z : Fin (2 * (n * n)) → ℝ) (_hx : x ∈ Set.Icc 0 1) (_hz : z ∈ Set.Icc 0 1) :
    let K : ℝ := 10 ^ 6 * ((2 * (n * n) : ℕ) : ℝ) ^ 3
    ‖fderiv ℝ (schubertCoords u v w hb) x‖ ≤ K ∧
      ‖fderiv ℝ (schubertCoords u v w hb) x - fderiv ℝ (schubertCoords u v w hb) z‖ ≤
        K * ‖x - z‖ ∧
      |schubertBranchMarker u v w hb x - schubertBranchMarker u v w hb z| ≤
        K * ‖x - z‖ :=
  analytic_bounds_global n u v w hb x z

end Sandwich
