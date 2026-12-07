import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.ComplexProjData
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.OrderedPairs

/-! # Approximate the complex roots by pairing the real projection coordinates -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial

private noncomputable def neffDistinctPairs (p : ℤ[X]) (width precision : ℕ) : List
    GaussianRational :=
  let n := p.natDegree
  let projectedWidth := neffCoordinateWidth n width
  let guard := neffCoordinateGuard p width precision
  let re := neffIntegralRealRootList (neffCoordinateProjection p .real) projectedWidth guard
  let im := neffIntegralRealRootList (neffCoordinateProjection p .imag) projectedWidth guard
  let δ := (1 / 2 : ℚ) ^ neffCoordinateSeparationBits p width
  rationalPairList p re.get im.get ((δ / 2) ^ n)

/-- The finite complex output for a squarefree integral input. -/
noncomputable def neffDistinctComplexRootList (p : ℤ[X]) (width precision : ℕ) : List
    GaussianRational :=
  if p.natDegree = 0 then [] else neffDistinctPairs p width precision

private theorem neffDistinctPairs_accuracy {p : ℤ[X]} (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (width precision : ℕ) (hcoeff : ∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ width)
    (hsep : (p.map (Int.castRingHom ℂ)).Separable) :
    Multiset.Rel (fun x y : ℂ => ‖y - x‖ ≤ 1 / (2 : ℝ) ^ (precision + 1))
      (p.map (Int.castRingHom ℂ)).roots ((neffDistinctPairs p width precision).map
        GaussianRational.toComplex : Multiset ℂ) := by
  let n := p.natDegree
  let z := p.map (Int.castRingHom ℂ)
  let md := neffCoordinateWidth n width
  let xr := neffCoordinateProjection p .real
  let yr := neffCoordinateProjection p .imag
  let G := neffCoordinateGuard p width precision
  let re := neffIntegralRealRootList xr md G
  let im := neffIntegralRealRootList yr md G
  let s := neffCoordinateSeparationBits p width
  let δ := (1 / 2 : ℝ) ^ s
  let ε := (1 / 2 : ℝ) ^ G
  let threshold := (((1 / 2 : ℚ) ^ s) / 2) ^ n
  have hzinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hznz : z ≠ 0 := (Polynomial.map_ne_zero_iff hzinj).mpr hp
  have hzdeg : z.natDegree = n := natDegree_map_eq_of_injective hzinj p
  let e := finCongr hzdeg.symm
  let roots : Fin n → ℂ := complexRootEnumeration z ∘ e
  have hinj : Function.Injective roots := (complexRootEnumeration_injective hsep).comp e.injective
  have hfac : z = C z.leadingCoeff * ∏ i, (X - C (roots i)) := by
    exact (complexRootEnumeration_factor_general z).trans (congrArg (fun p : ℂ[X] =>
      C z.leadingCoeff * p) ((e.prod_comp (fun i => X - C (complexRootEnumeration z i))).symm))
  have hroot (i : Fin n) : z.IsRoot (roots i) := complexRootEnumeration_isRoot hznz (e i)
  have hlead₁ : 1 ≤ ‖z.leadingCoeff‖ := by
    change 1 ≤ ‖(p.map (Int.castRingHom ℂ)).leadingCoeff‖
    rw [leadingCoeff_map_of_injective hzinj]
    change 1 ≤ ‖(p.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp))
  have hlead₂ : ‖z.leadingCoeff‖ ≤ (2 : ℝ) ^ width := by
    change ‖(p.map (Int.castRingHom ℂ)).leadingCoeff‖ ≤ _
    rw [leadingCoeff_map_of_injective hzinj]
    exact (Complex.norm_intCast _).trans_le (hcoeff n)
  obtain ⟨hxr, hxc⟩ := neffCoordinateProjection_bounded hp hn width hcoeff .real
  obtain ⟨hyr, hyc⟩ := neffCoordinateProjection_bounded hp hn width hcoeff .imag
  obtain ⟨xx, hxx, hxroots, hx, hxsep⟩ := neffIntegralRealRootList_spec hxr md G hxc
  obtain ⟨yy, hyy, hyroots, hy, hysep⟩ := neffIntegralRealRootList_spec hyr md G hyc
  have hxcover (i : Fin n) : ∃ j, xx j = (roots i).re :=
    (hxroots (roots i).re).mp (neffCoordinateProjection_isRoot hp hn (hroot i) .real)
  have hycover (i : Fin n) : ∃ j, yy j = (roots i).im :=
    (hyroots (roots i).im).mp (neffCoordinateProjection_isRoot hp hn (hroot i) .imag)
  let sx := integerRootSeparationBits (neffProjectionFactor xr).natDegree
    (integerMonicFactorCoefficientBits xr.natDegree md)
  let sy := integerRootSeparationBits (neffProjectionFactor yr).natDegree
    (integerMonicFactorCoefficientBits yr.natDegree md)
  have hsx : δ ≤ (1 / 2 : ℝ) ^ sx :=
    (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mpr (le_max_left sx sy)
  have hsy : δ ≤ (1 / 2 : ℝ) ^ sy :=
    (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mpr (le_max_right sx sy)
  have hradius (i : Fin n) : ‖roots i‖ ≤ (2 : ℝ) ^ (width + 1) :=
    integerPolynomial_rootRadius hp hcoeff (hroot i)
  have hguard := coordinateGuardPrecision_spec n width s precision ‖z.leadingCoeff‖ hlead₂
  have he : ε ≤ δ / 2 ∧ ‖z.leadingCoeff‖ *
      (2 * ε * (2 * ((2 : ℝ) ^ (width + 1)) + 2 * ε) ^ (n - 1)) < (δ / 2) ^ n ∧
      2 * ε ≤ 1 / (2 : ℝ) ^ (precision + 1) := by
    have hδ : δ = 1 / (2 : ℝ) ^ s := by simp only [δ, div_pow, one_pow]
    have hε : ε = 1 / (2 : ℝ) ^ G := by simp only [ε, div_pow, one_pow]
    rw [hδ, hε]
    exact hguard
  have ht : (threshold : ℝ) = (δ / 2) ^ n := by dsimp [threshold, δ]; push_cast; rfl
  obtain ⟨f, hf⟩ := rationalAcceptedPairs_equiv p roots hinj z.leadingCoeff hfac hlead₁ re.get
    im.get xx yy
    hxx hyy (show 0 < δ by dsimp [δ]; positivity) (show 0 ≤ ε by dsimp [ε]; positivity) he.1 hradius
    hx hy (fun i j h => hsx.trans (hxsep i j h)) (fun i j h => hsy.trans (hysep i j h))
    hxcover hycover he.2.1 ht
  exact rationalPairList_rel p roots re.get im.get threshold z.leadingCoeff
    (leadingCoeff_ne_zero.mpr hznz)
    hfac f (fun i => (hf i).trans he.2.2)

/-- The ordered accepted pairs approximate the distinct complex roots to half
the final output tolerance. -/
theorem neffDistinctComplexRootList_accuracy {p : ℤ[X]} (hp : p ≠ 0) (width precision : ℕ)
    (hcoeff : ∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ width)
    (hsep : (p.map (Int.castRingHom ℂ)).Separable) :
    Multiset.Rel (fun x y : ℂ => ‖y - x‖ ≤ 1 / (2 : ℝ) ^ (precision + 1))
      (p.map (Int.castRingHom ℂ)).roots ((neffDistinctComplexRootList p width precision).map
        GaussianRational.toComplex : Multiset ℂ) := by
  unfold neffDistinctComplexRootList
  split_ifs with h
  · have hr : (p.map (Int.castRingHom ℂ)).roots = 0 := by
      rw [eq_C_of_natDegree_eq_zero h, map_C, roots_C]
    rw [hr]
    exact Multiset.Rel.zero
  · exact neffDistinctPairs_accuracy hp (Nat.pos_of_ne_zero h) width precision hcoeff hsep

end PolynomialSystems
