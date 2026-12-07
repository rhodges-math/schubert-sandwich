import SchubertSandwich.PolynomialSystems.Elimination.MatchedRootMultiplicities

/-! # Continuity of derivative evaluations in coefficients and evaluation points -/

namespace PolynomialSystems

open Polynomial Filter Topology

variable {T : Type*} [TopologicalSpace T]

/-- Derivative evaluation is jointly continuous for a finite coefficient family. -/
theorem continuous_iterateDerivativeEval {K : Type*} [NormedField K] (q : T → Polynomial K) {c : ℕ}
    (hd : ∀ t, (q t).natDegree ≤ c)
    (hc : ∀ j, Continuous (fun t => (q t).coeff j)) (k : ℕ) :
    Continuous (fun z : T × K => ((derivative^[k]) (q z.1)).eval z.2) := by
  have hBound (t : T) : ((derivative^[k]) (q t)).natDegree < c + 1 := by
    exact (natDegree_iterate_derivative _ _).trans_lt
      (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (hd t)))
  have hEq (z : T × K) : ((derivative^[k]) (q z.1)).eval z.2 =
      ∑ j ∈ Finset.range (c + 1), ((derivative^[k]) (q z.1)).coeff j * z.2 ^ j :=
    eval_eq_sum_range' (hBound z.1) z.2
  simp_rw [hEq]
  apply continuous_finsetSum _
  intro j _
  simp only [coeff_iterate_derivative, nsmul_eq_mul]
  exact (continuous_const.mul ((hc (j + k)).comp continuous_fst)).mul (continuous_snd.pow j)

/-- At a nonzero derivative evaluation, all nearby parameter and argument
pairs have nonzero derivative evaluation. -/
theorem eventually_derivativeEval_ne_zero (q : T → Polynomial ℂ) {c : ℕ}
    (hd : ∀ t, (q t).natDegree ≤ c)
    (hc : ∀ j, Continuous (fun t => (q t).coeff j)) {k : ℕ} {t : T} {a : ℂ}
    (h : ((derivative^[k]) (q t)).eval a ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ s in 𝓝 t, ∀ b : ℂ, dist b a < r → ((derivative^[k]) (q s)).eval b ≠ 0 := by
  let f := fun z : T × ℂ => ((derivative^[k]) (q z.1)).eval z.2
  have hOpen : IsOpen (f ⁻¹' {0}ᶜ) := isClosed_singleton.isOpen_compl.preimage
    (continuous_iterateDerivativeEval q hd hc k)
  obtain ⟨U, hU, V, hV, hSub⟩ := mem_nhds_prod_iff.mp (hOpen.mem_nhds h)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r, hr, ?_⟩
  filter_upwards [hU] with s hs b hb
  have hPair : (s, b) ∈ U ×ˢ V := ⟨hs, hBall (Metric.mem_ball.mpr hb)⟩
  exact hSub hPair

end PolynomialSystems
