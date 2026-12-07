import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityAgreement
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.FeasibilityRows

/-! # Coordinate order for the final chart's single fiber variable -/

namespace PolynomialSystems

open MvPolynomial

/-- The one free coordinate is the fiber, with an empty base. -/
abbrev freeChartSplitEquiv : Fin 1 ≃ Fin 1 ⊕ Fin 0 :=
  (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin (1 + 0)).symm

/-- The single free coordinate belongs to the chart variable block. -/
theorem freeChartSplitEquiv_apply (i : Fin 1) : freeChartSplitEquiv i = Sum.inl i := by
  have h : (Fin.castAdd 0 i : Fin 1) = i := Fin.ext rfl
  exact (congrArg freeChartSplitEquiv h.symm).trans (finSumFinEquiv_symm_apply_castAdd (n := 0) i)

/-- With no base coordinates the flattened input has its original order. -/
theorem samplingFiberInput_freeChart {m : ℕ} (g : Fin m → MvPolynomial (Fin 1) ℤ) (i : Fin m) :
    samplingFiberPolynomial freeChartSplitEquiv g i = g i := by
  have h : (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin 1) ∘ freeChartSplitEquiv = id :=
    funext fun j => (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin (1 + 0)).apply_symm_apply j
  change rename ((finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin 1) ∘ freeChartSplitEquiv) (g i) = _
  rw [h, rename_id_apply]

private theorem freeChartSplit_specialize (p : MvPolynomial (Fin 1) ℤ) :
    map (samplingBaseEval (fun x : Fin 0 => x.elim0)) (splitBlockPolynomial freeChartSplitEquiv p) =
      map (Int.castRingHom ℝ) p := by
  let eval := samplingBaseEval (fun x : Fin 0 => x.elim0)
  let F := (map eval).comp (splitBlockPolynomial freeChartSplitEquiv)
  have h : F = map (Int.castRingHom ℝ) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change map eval (sumRingEquiv ℤ (Fin 1) (Fin 0) (rename freeChartSplitEquiv (C z))) = _
      rw [rename_C, sumRingEquiv_C, map_C, map_C]
      change MvPolynomial.C (samplingBaseEval (fun x : Fin 0 => x.elim0) (C z)) =
        MvPolynomial.C ((Int.castRingHom ℝ) z)
      rw [samplingBaseEval, eval₂Hom_C]
    · intro i
      change map eval (sumRingEquiv ℤ (Fin 1) (Fin 0) (rename freeChartSplitEquiv (X i))) = _
      rw [rename_X, freeChartSplitEquiv_apply, sumRingEquiv_X_inl, map_X, map_X]
  exact DFunLike.congr_fun h p

/-- Specializing the split integer tests gives the exact real tests of the last chart. -/
theorem BlockState.freeChartTests_specialize (S : BlockState []) (D : ℕ) :
    samplingSpecialize (fun i => splitBlockPolynomial freeChartSplitEquiv (S.freeChartIntegerTests
      D i))
      (fun x : Fin 0 => x.elim0) = S.freeChartTests D := by
  funext i
  exact (freeChartSplit_specialize (S.freeChartIntegerTests D i)).trans (S.freeChartIntegerTests_map
    D i)

end PolynomialSystems
