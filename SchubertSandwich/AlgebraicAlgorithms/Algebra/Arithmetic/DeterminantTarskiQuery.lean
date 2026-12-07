import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.DeterminantSturm
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DeterminantGcdInitial
import SchubertSandwich.PolynomialSystems.Elimination.OrderedSturmSquarefree
import SchubertSandwich.PolynomialSystems.Roadmaps.SignMoments
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.DeterminantQueryOverReals
import Mathlib.Basic.Sign.Basic

/-! # Determinant-based Tarski queries with zero and repeated values -/

namespace PolynomialSystems

open Polynomial

private theorem normalized_factor_div_associated {K : Type*} [Field K] [DecidableEq K]
    {p g : Polynomial K}
    (hp : p ≠ 0) (hg : g ∣ p) :
    Associated (p / g) (p / normalize g) := by
  have hg₀ : g ≠ 0 := fun h => hp (zero_dvd_iff.mp (h ▸ hg))
  have hn := (monic_normalize hg₀).ne_zero
  have h₁ := EuclideanDomain.mul_div_cancel' hg₀ hg
  have h₂ := EuclideanDomain.mul_div_cancel' hn ((normalize_associated g).dvd.trans hg)
  apply Associated.of_mul_left ?_ (associated_normalize g) hg₀
  rw [h₁, h₂]
  exact Associated.refl _

private theorem isRoot_map_iff_of_associated {K L : Type*} [Field K] [Field L]
    {p q : Polynomial K} (f : K →+* L) (h : Associated p q) (x : L) :
    (p.map f).IsRoot x ↔ (q.map f).IsRoot x := by
  rw [← dvd_iff_isRoot, ← dvd_iff_isRoot]
  exact (h.map (Polynomial.mapRingHom f)).dvd_iff_dvd_right

private theorem determinantSquarefreePart_spec {p : Polynomial ℚ} (hp : p ≠ 0) :
    (determinantSquarefreePart p).Separable ∧ ∀ x : ℝ,
      ((determinantSquarefreePart p).map (Rat.castHom ℝ)).IsRoot x ↔
        (p.map (Rat.castHom ℝ)).IsRoot x := by
  have ha : Associated (squarefreeQueryPolynomial p) (determinantSquarefreePart p) := by
    rw [determinantSquarefreePart_eq hp]
    exact normalized_factor_div_associated hp (EuclideanDomain.gcd_dvd_left _ _)
  refine ⟨ha.separable (separable_squarefreeQueryPolynomial hp), fun x => ?_⟩
  rw [← isRoot_map_iff_of_associated (Rat.castHom ℝ) ha x]
  have hmap : (squarefreeQueryPolynomial p).map (Rat.castHom ℝ) =
      squarefreeQueryPolynomial (p.map (Rat.castHom ℝ)) := by
    rw [squarefreeQueryPolynomial, squarefreeQueryPolynomial, Polynomial.map_div, ← gcd_map,
      derivative_map]
  rw [hmap, isRoot_squarefreeQueryPolynomial_iff (Polynomial.map_ne_zero hp)]

/-- Remove the common roots of a separable polynomial and its test using the
same determinant representation as for squarefree preprocessing. -/
noncomputable def determinantNonzeroTestPart {K : Type*} [Field K] [DecidableEq K]
    (p g : Polynomial K) : Polynomial K :=
  determinantPolynomialQuotient p (determinantPolynomialGcdInitial p g)

private theorem determinantNonzeroTestPart_spec {p g : Polynomial ℚ} (hp : p.Separable) :
    (determinantNonzeroTestPart p g).Separable ∧ IsCoprime (determinantNonzeroTestPart p g) g ∧
      ∀ x : ℝ, ((determinantNonzeroTestPart p g).map (Rat.castHom ℝ)).IsRoot x ↔
        (p.map (Rat.castHom ℝ)).IsRoot x ∧ ¬(g.map (Rat.castHom ℝ)).IsRoot x := by
  let d := EuclideanDomain.gcd p g
  have hd : d ∣ p := EuclideanDomain.gcd_dvd_left _ _
  have hd₀ : d ≠ 0 := fun h => hp.ne_zero (zero_dvd_iff.mp (h ▸ hd))
  have hn : normalize d ∣ p := (normalize_associated d).dvd.trans hd
  have he : determinantNonzeroTestPart p g = p / normalize d := by
    rw [determinantNonzeroTestPart, determinantPolynomialGcdInitial_eq]
    exact determinantPolynomialQuotient_eq hp.ne_zero (monic_normalize hd₀).ne_zero
      (natDegree_le_of_dvd hn hp.ne_zero)
  have ha : Associated (nonzeroTestPolynomial p g) (determinantNonzeroTestPart p g) := by
    rw [he]
    exact normalized_factor_div_associated hp.ne_zero hd
  obtain ⟨hs, hcop, _⟩ := nonzeroTestPolynomial_spec (g := g) hp
  refine ⟨ha.separable hs, hcop.of_isCoprime_of_dvd_left ha.dvd', fun x => ?_⟩
  rw [← isRoot_map_iff_of_associated (Rat.castHom ℝ) ha x]
  have hmap : (nonzeroTestPolynomial p g).map (Rat.castHom ℝ) =
      nonzeroTestPolynomial (p.map (Rat.castHom ℝ)) (g.map (Rat.castHom ℝ)) := by
    rw [nonzeroTestPolynomial, nonzeroTestPolynomial, Polynomial.map_div, ← gcd_map]
  rw [hmap]
  exact (nonzeroTestPolynomial_spec (g := g.map (Rat.castHom ℝ)) (hp.map)).2.2 x

/-- A determinant query after substituting earlier real algebraic coordinates. -/
noncomputable def determinantRealQuery (p g : Polynomial ℝ) : ℤ :=
  if p = 0 then 0 else
    let q := determinantNonzeroTestPart (determinantSquarefreePart p) g
    determinantEndpointQuery evaluationSign q (determinantPolynomialRemainder (q.derivative * g) q)

private theorem isRoot_iff_of_associated {p q : Polynomial ℝ} (h : Associated p q) (x : ℝ) :
    p.IsRoot x ↔ q.IsRoot x := by
  rw [← dvd_iff_isRoot, ← dvd_iff_isRoot]
  exact h.dvd_iff_dvd_right

private theorem determinantNonzeroTestPart_spec_real {p g : Polynomial ℝ} (hp : p.Separable) :
    (determinantNonzeroTestPart p g).Separable ∧ IsCoprime (determinantNonzeroTestPart p g) g ∧
      ∀ x : ℝ, (determinantNonzeroTestPart p g).IsRoot x ↔ p.IsRoot x ∧ ¬g.IsRoot x := by
  let d := EuclideanDomain.gcd p g
  have hd : d ∣ p := EuclideanDomain.gcd_dvd_left _ _
  have hd₀ : d ≠ 0 := fun h => hp.ne_zero (zero_dvd_iff.mp (h ▸ hd))
  have hn : normalize d ∣ p := (normalize_associated d).dvd.trans hd
  have he : determinantNonzeroTestPart p g = p / normalize d := by
    rw [determinantNonzeroTestPart, determinantPolynomialGcdInitial_eq]
    exact determinantPolynomialQuotient_eq hp.ne_zero (monic_normalize hd₀).ne_zero
      (natDegree_le_of_dvd hn hp.ne_zero)
  have ha : Associated (nonzeroTestPolynomial p g) (determinantNonzeroTestPart p g) := by
    rw [he]
    exact normalized_factor_div_associated hp.ne_zero hd
  obtain ⟨hs, hcop, hRoot⟩ := nonzeroTestPolynomial_spec (g := g) hp
  exact ⟨ha.separable hs, hcop.of_isCoprime_of_dvd_left ha.dvd', fun x =>
    (isRoot_iff_of_associated ha x).symm.trans (hRoot x)⟩

/-- The same finite determinant construction counts signs at the distinct
roots even over successively specialized coefficient fields. -/
theorem determinantRealQuery_eq_rootSum {p g : Polynomial ℝ} (hp : p ≠ 0) :
    determinantRealQuery p g = ∑ x ∈ p.roots.toFinset, signedInteger (SignType.sign
      (g.eval x)) := by
  classical
  have ha : Associated (squarefreeQueryPolynomial p) (determinantSquarefreePart p) := by
    rw [determinantSquarefreePart_eq hp]
    exact normalized_factor_div_associated hp (EuclideanDomain.gcd_dvd_left _ _)
  let q := determinantNonzeroTestPart (determinantSquarefreePart p) g
  obtain ⟨hq, hC, hR⟩ := determinantNonzeroTestPart_spec_real (g := g)
    (ha.separable (separable_squarefreeQueryPolynomial hp))
  have hq₀ : q ≠ 0 := hq.ne_zero
  have hRoot : q.roots.toFinset = p.roots.toFinset.filter (fun x => ¬g.IsRoot x) := by
    ext x
    simp only [Multiset.mem_toFinset, Finset.mem_filter, mem_roots hq₀, mem_roots hp]
    rw [show q.IsRoot x ↔ (determinantSquarefreePart p).IsRoot x ∧ ¬g.IsRoot x from hR x]
    rw [← isRoot_iff_of_associated ha x, isRoot_squarefreeQueryPolynomial_iff hp]
  change (if p = 0 then 0 else
    determinantEndpointQuery evaluationSign q (determinantPolynomialRemainder (q.derivative
      * g) q)) = _
  rw [ite_eq_right hp, determinantPolynomialRemainder_eq, determinantEndpointQuery_mod_realRootSum
    hq hC,
    hRoot, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  let y := g.eval x
  change (if ¬y = 0 then if 0 < y then 1 else -1 else 0) = signedInteger (SignType.sign y)
  rcases lt_trichotomy y 0 with h | h | h
  · simp [h, h.ne, h.not_gt, signedInteger]
  · simp [h, signedInteger]
  · simp [h, h.ne', signedInteger]

end PolynomialSystems
