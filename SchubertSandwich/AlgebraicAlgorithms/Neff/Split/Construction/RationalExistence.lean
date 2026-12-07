import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.RationalSpec

/-! # A rational search always finds a balanced contour choice -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial Classical ComplexConjugate

/-- The exact determinant tests find a valid member of the finite candidate list. -/
theorem chooseRationalNeffSplit_exists {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (hinj : Function.Injective roots) (reflect : ι ≃ ι)
    (hconj : ∀ i, roots (reflect i) = conj (roots i))
    (hn : 2 ≤ Fintype.card ι) {p : ℚ[X]} {first last : ℤ} {radius : ℝ} {cap δ R : ℚ}
    (hp : IsCoprime (p.map (Rat.castHom ℝ)) (p.map (Rat.castHom ℝ)).derivative)
    (hfac : (p.map (Rat.castHom ℝ)).map Complex.ofRealHom = ∏ i, (X - C (roots i)))
    (hq : ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).Separable)
    (hδ : 0 < (δ : ℝ)) (hradius : 0 ≤ radius) (hR : 2 * (cap : ℝ) < (R : ℝ))
    (hbound : ∀ i, ‖roots i‖ ≤ radius) (hslack : 16 * (δ : ℝ) ≤ (cap : ℝ) - radius)
    (hsep : ∀ z w : ℂ, ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).eval z = 0 →
      ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).eval w = 0 → z ≠ w → 160 * (δ : ℝ) < ‖z - w‖)
    (hj : first ≤ last) (hfirst : (2 : ℝ) ^ first ≤ 8 * (δ : ℝ) * (Fintype.card ι : ℝ)⁻¹)
    (hlast : ((Fintype.card ι : ℝ)⁻¹ + 1) * radius ≤ (2 : ℝ) ^ last) :
    ∃ s, chooseRationalNeffSplit p first last cap δ R = some s := by
  let n := Fintype.card ι
  let P := (p.map (Rat.castHom ℝ)).map Complex.ofRealHom
  have hn' : 0 < n := by omega
  have hroot (i : ι) : P.eval (roots i) = 0 := by
    change ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).eval (roots i) = 0
    rw [hfac, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hdeg : p.natDegree = n := neffSplitDegree roots p hfac
  have hsep' (z w : ℂ) (hz : P.eval z = 0) (hw : P.eval w = 0) (hne : z ≠ w) :
      3 * (δ : ℝ) < ‖z - w‖ :=
    (by linarith : 3 * (δ : ℝ) ≤ 160 * (δ : ℝ)).trans_lt (hsep z w hz hw hne)
  obtain ⟨x, hx, hcap, _, hbalance, hclear⟩ :=
    exists_neffSplittingCandidate roots hinj reflect hconj hn hp hfac hδ hradius hbound hslack
      hsep hj hfirst hlast
  rw [← rationalNeffSplittingCandidates_map] at hx
  obtain ⟨y, hy, he⟩ := List.mem_map.mp hx
  have hyne (i : ι) : (↑(y : ℝ) : ℂ) ≠ roots i := by
    intro hi
    have hc := hclear (roots i) (hroot i)
    rw [← he, hi, sub_self, norm_zero] at hc
    exact hδ.not_gt hc
  obtain ⟨j, hjrange, _, _, hgap⟩ := exists_neffSplittingBand roots hn' hyne
  let s : RationalNeffSplit := ⟨y, j⟩
  have hs : s.band < 2 * n + 1 := hjrange
  have hgeom : NeffSplitGeometry roots P s cap δ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change |(y : ℝ)| < (cap : ℝ)
      rwa [he]
    · intro z hz
      change (δ : ℝ) < ‖(↑(y : ℝ) : ℂ) - z‖
      rw [he]
      exact hclear z hz
    · simpa only [RationalNeffSplit.low_cast, RationalNeffSplit.high_cast] using hgap
    · intro side
      have htop := s.high_le hn' hs
      have hpos := (s.band_order hn').1.trans_lt (s.band_order hn').2
      have hsub : (univ.filter fun i => splittingCone side (s.center : ℝ) (s.high n : ℝ)
        (roots i)) ⊆
          univ.filter fun i => splittingCone side x (n : ℝ)⁻¹ (roots i) := by
        intro i hi
        obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hm, he ▸ splittingCone_mono side (s.center : ℝ) hpos htop hi⟩
      exact (Nat.mul_le_mul_left 24 (Finset.card_le_card hsub)).trans (hbalance side)
  have hcap' (i : ι) : |(roots i).re| ≤ (cap : ℝ) :=
    (Complex.abs_re_le_norm _).trans ((hbound i).trans (by linarith))
  have htest := (rationalNeffSplitPass_spec roots s hfac hq hδ hR hn' hcap' hsep').mpr hgeom
  have hm : s ∈ rationalNeffSplitOptions p first last cap δ := by
    apply List.mem_flatMap.mpr
    refine ⟨y, hy, List.mem_map.mpr ⟨j, List.mem_range.mpr ?_, rfl⟩⟩
    rwa [hdeg]
  have his : (chooseRationalNeffSplit p first last cap δ R).isSome := List.find?_isSome.mpr ⟨s,
    hm, htest⟩
  cases heq : chooseRationalNeffSplit p first last cap δ R with
  | none => simp [heq] at his
  | some s => exact ⟨s, rfl⟩

end PolynomialSystems
