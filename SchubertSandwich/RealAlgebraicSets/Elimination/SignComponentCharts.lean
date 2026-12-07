import SchubertSandwich.RealAlgebraicSets.Elimination.SignComponentResultants
import SchubertSandwich.PolynomialSystems.Elimination.RealProjectedCharts

/-! # A finite list of Taylor chart shapes samples every connected sign component -/

namespace PolynomialSystems

open MvPolynomial Set
open scoped Classical

variable {ι : Type*} [Fintype ι] {n : ℕ}

private theorem exists_real_projectedChart_of_finset {D : ℕ}
    (R : MvPolynomial (Option (Fin n)) ℝ) (I : Finset (Fin D))
    (v : Fin D → Option (Fin n) → ℂ) (hv : ∀ i ∈ I, v i ≠ 0) (c : ℂ) (hc : c ≠ 0)
    (hR : map Complex.ofRealHom R = C c * ∏ i ∈ I, projectiveLinear (v i))
    (i : Fin D) (hiI : i ∈ I) (hi : v i none ≠ 0) (x : Fin n → ℝ)
    (hx : ∀ j, (x j : ℂ) = affineCoordinates (v i) j) :
    ∃ (a : ℕ) (m : ℕ) (t : ℝ), a ≤ n * D ^ 2 ∧ m < D ∧
      (projectToUnivariate (momentDirection a) R).IsRoot t ∧
      (projectedChart R a m none).eval t ≠ 0 ∧
      ∀ j, (projectedChart R a m (some j)).eval t / (projectedChart R a m none).eval t = x j := by
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let w (j : Fin I.card) := v (e j).val
  let i' := e.symm ⟨i, hiI⟩
  have hIndex : e i' = ⟨i, hiI⟩ := e.apply_symm_apply _
  have hI : I.card ≤ D := (Finset.card_le_univ I).trans_eq (Fintype.card_fin D)
  have hProd : ∏ j, projectiveLinear (w j) = ∏ j ∈ I, projectiveLinear (v j) :=
    (e.prod_comp (fun j : I => projectiveLinear (v j.val))).trans
      (Finset.prod_coe_sort I (fun j => projectiveLinear (v j)))
  have hFactor : map Complex.ofRealHom R = C c * ∏ j, projectiveLinear (w j) := by rwa [hProd]
  have hi' : w i' none ≠ 0 := by simpa only [w, hIndex] using hi
  have hx' (j : Fin n) : (x j : ℂ) = affineCoordinates (w i') j := by
    simpa only [w, hIndex] using hx j
  obtain ⟨a, m, t, ha, hm, hRoot, hDenom, hCoord⟩ := exists_real_projectedChart R w
    (fun j => hv (e j).val (e j).property) c hc hFactor i' hi' x hx'
  exact ⟨a, m, t, ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hI _)), hm.trans_le hI,
    hRoot, hDenom, hCoord⟩

/-- Every connected sign component contains an affine point recovered from a
root of a bounded projection of a nested resultant coefficient. -/
theorem exists_projected_chart_in_signComponent (g : ι → MvPolynomial (Fin n) ℝ)
    (s : ι → SignType) {d : ℕ} (hd : 1 < d) (he : Even d)
    (hg : ∀ i, (g i).totalDegree ≤ d - 1)
    (a : Option (LiftedSignTest ι) → ℝ) (ha : ∀ i, 0 < a i) (ha₀ : 1 ≤ a none)
    (haInj : Function.Injective a)
    (x : Fin n → ℝ) (hx : ∀ i, SignType.sign (aeval x (g i)) = s i) :
    let G := finiteLiftedSignTest g
    let S := liftedSignConstraints s
    let f : MvPolynomial (Fin (n + 1)) ℝ := diagonalMomentConstraint d (a none)
    let D₀ := 2 * d * (1 + (n + 1))
    let q := (negativePurePowers D₀ : MvPolynomial (Fin (n + 1)) ℝ)
    let N := (D₀ - 1) ^ (n + 1)
    ∃ (D : ActiveConstraintSet S (n + 1)) (k j ell b m : ℕ) (t : ℝ),
      let R := projectedGradientCoefficient
        (deformedStationarityLine f G (a ∘ some) d D.val) q (D₀ - 1) k j ell
      let u := projectedChart R b m
      b ≤ n * N ^ 2 ∧ m < N ∧ (projectToUnivariate (momentDirection b) R).IsRoot t ∧
      (u none).eval t ≠ 0 ∧
      (fun r => (u (some r)).eval t / (u none).eval t) ∈
        connectedComponentIn {x : Fin n → ℝ | ∀ i, SignType.sign (aeval x (g i)) = s i} x := by
  obtain ⟨D, k, j, ell, I, c, v, y, hc, hv, hFactor, hy, i, hiI, hi, hY⟩ :=
    exists_resultant_sample_in_signComponent g s hd he hg a ha ha₀ haInj x hx
  obtain ⟨b, m, t, hb, hm, hRoot, hDenom, hCoord⟩ :=
    exists_real_projectedChart_of_finset _ I v hv c hc hFactor i hiI hi y hY
  exact ⟨D, k, j, ell, b, m, t, hb, hm, hRoot, hDenom, (funext hCoord).symm ▸ hy⟩

end PolynomialSystems
