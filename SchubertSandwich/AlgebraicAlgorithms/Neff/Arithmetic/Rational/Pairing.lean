import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.CoordinateRecovery
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.TaylorPanel

/-! # Exact rational acceptance of approximate coordinate pairs -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial Classical

/-- The squared norm of the exact Gaussian rational evaluation. -/
noncomputable def rationalPairNormSquare (p : ℤ[X]) (x y : ℚ) : ℚ :=
  let z := (p.map (Int.castRingHom GaussianRational)).eval ⟨x, y⟩
  z.re ^ 2 + z.im ^ 2

private theorem rationalPairNormSquare_cast (p : ℤ[X]) (x y : ℚ) :
    (rationalPairNormSquare p x y : ℝ) = ‖(p.map (Int.castRingHom ℂ)).eval ⟨x, y⟩‖ ^ 2 := by
  let z : GaussianRational := ⟨x, y⟩
  let q := p.map (Int.castRingHom GaussianRational)
  have hz : GaussianRational.toComplex z = (⟨x, y⟩ : ℂ) := by apply Complex.ext <;> simp [z]
  have hp : q.map GaussianRational.toComplex = p.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    ext o
    simp
  have h := Polynomial.eval_map_apply GaussianRational.toComplex z (p := q)
  unfold rationalPairNormSquare
  rw [← Complex.normSq_eq_norm_sq, ← hp, ← hz, h, Complex.normSq_apply]
  change (↑((q.eval z).re ^ 2 + (q.eval z).im ^ 2 : ℚ) : ℝ) = _
  simp only [Rat.cast_add, Rat.cast_mul, GaussianRational.toComplex_re,
    GaussianRational.toComplex_im, pow_two]

/-- Search the Cartesian product of the two projection lists, using only exact
rational comparisons of a squared norm. -/
noncomputable def rationalAcceptedPairs {xCount yCount : ℕ} (p : ℤ[X])
    (re : Fin xCount → ℚ) (im : Fin yCount → ℚ) (threshold : ℚ) : Finset (Fin xCount × Fin
      yCount) :=
  univ.filter fun j => rationalPairNormSquare p (re j.1) (im j.2) < threshold ^ 2

/-- The exact acceptance predicate equals the complex norm threshold test. -/
theorem rationalAcceptedPairs_mem {xCount yCount : ℕ} (p : ℤ[X])
    (re : Fin xCount → ℚ) (im : Fin yCount → ℚ) {threshold : ℚ} (ht : 0 ≤ (threshold : ℝ))
    (j : Fin xCount × Fin yCount) :
    j ∈ rationalAcceptedPairs p re im threshold ↔
      ‖(p.map (Int.castRingHom ℂ)).eval ⟨re j.1, im j.2⟩‖ < (threshold : ℝ) := by
  simp only [rationalAcceptedPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Rat.cast_lt (K := ℝ), Rat.cast_pow, rationalPairNormSquare_cast,
    sq_lt_sq₀ (norm_nonneg _) ht]

/-- Every accepted pair encodes a unique distinct root if the original
projection lists enumerate their coordinates without repetitions. -/
theorem rationalAcceptedPairs_equiv {n xCount yCount : ℕ} (p : ℤ[X]) (roots : Fin n → ℂ)
    (hinj : Function.Injective roots) (lead : ℂ)
    (hfac : p.map (Int.castRingHom ℂ) = C lead * ∏ i, (X - C (roots i))) (hlead : 1 ≤ ‖lead‖)
    (re : Fin xCount → ℚ) (im : Fin yCount → ℚ) (xx : Fin xCount → ℝ) (yy : Fin yCount → ℝ)
    (hinjx : Function.Injective xx) (hinjy : Function.Injective yy)
    {B δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (hsep : ε ≤ δ / 2) (hradius : ∀ i, ‖roots i‖ ≤ B)
    (hx : ∀ j, |(re j : ℝ) - xx j| ≤ ε) (hy : ∀ j, |(im j : ℝ) - yy j| ≤ ε)
    (hgapx : ∀ j t, xx j ≠ xx t → δ ≤ |xx j - xx t|)
    (hgapy : ∀ j t, yy j ≠ yy t → δ ≤ |yy j - yy t|)
    (hcoverx : ∀ i, ∃ j, xx j = (roots i).re)
    (hcovery : ∀ i, ∃ j, yy j = (roots i).im)
    (hsmall : ‖lead‖ * (2 * ε * (2 * B + 2 * ε) ^ (n - 1)) < (δ / 2) ^ n)
    {threshold : ℚ} (ht : (threshold : ℝ) = (δ / 2) ^ n) :
    ∃ f : Fin n ≃ {j // j ∈ rationalAcceptedPairs p re im threshold},
      ∀ i, ‖(⟨re (f i).val.1, im (f i).val.2⟩ : ℂ) - roots i‖ ≤ 2 * ε := by
  classical
  choose x hxcover using hcoverx
  choose y hycover using hcovery
  have ht₀ : 0 ≤ (threshold : ℝ) := by rw [ht]; positivity
  have hmem (j : Fin xCount × Fin yCount) :
      j ∈ rationalAcceptedPairs p re im threshold ↔ ∃ i, (⟨xx j.1, yy j.2⟩ : ℂ) = roots i := by
    rw [rationalAcceptedPairs_mem _ _ _ ht₀, ht]
    apply approximateCoordinatePair_criterion _ roots lead hfac hlead hδ hε hsep hradius (hx j.1)
      (hy j.2) _ _ hsmall
    · intro i hi
      rw [← hxcover i] at hi ⊢
      exact hgapx _ _ hi
    · intro i hi
      rw [← hycover i] at hi ⊢
      exact hgapy _ _ hi
  let g (i : Fin n) : {j // j ∈ rationalAcceptedPairs p re im threshold} :=
    ⟨(x i, y i), (hmem (x i, y i)).mpr ⟨i, Complex.ext (hxcover i) (hycover i)⟩⟩
  have hgInj : Function.Injective g := by
    intro i j hij
    have hp : (x i, y i) = (x j, y j) := congrArg Subtype.val hij
    apply hinj
    apply Complex.ext
    · rw [← hxcover i, ← hxcover j, show x i = x j from congrArg Prod.fst hp]
    · rw [← hycover i, ← hycover j, show y i = y j from congrArg Prod.snd hp]
  have hgSurj : Function.Surjective g := by
    intro j
    obtain ⟨i, h⟩ := (hmem j.val).mp j.property
    refine ⟨i, Subtype.ext (Prod.ext ?_ ?_)⟩
    · apply hinjx
      exact (hxcover i).trans (congrArg Complex.re h).symm
    · apply hinjy
      exact (hycover i).trans (congrArg Complex.im h).symm
  refine ⟨Equiv.ofBijective g ⟨hgInj, hgSurj⟩, fun i => ?_⟩
  have hre : |(re (x i) : ℝ) - (roots i).re| ≤ ε := by
    rw [← hxcover i]
    exact hx (x i)
  have him : |(im (y i) : ℝ) - (roots i).im| ≤ ε := by
    rw [← hycover i]
    exact hy (y i)
  change ‖(⟨re (x i), im (y i)⟩ : ℂ) - roots i‖ ≤ 2 * ε
  exact norm_pair_approx_le hre him

end PolynomialSystems
