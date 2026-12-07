import SchubertSandwich.SchubertIntersections.AmbientPairScheme
import SchubertSandwich.SchubertIntersections.GoodParameters

/-!
# An ambient polynomial excluding exceptional parameters

The closed exceptional locus pulls back to an ideal in the localized entry
ring. An ideal element separating one good point has a polynomial numerator;
that numerator vanishes on every exceptional invertible pair.
-/

noncomputable section

namespace SchubertIntersections

open AlgebraicGeometry CategoryTheory FlagVarieties Schubert AlgebraicIncidence
open scoped Classical

/-- Every good pair has a polynomial neighborhood excluding all exceptional pairs. -/
theorem exists_exceptionalPolynomial_at {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    (gh₀ : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hgood : gh₀ ∉ exceptionalParameters u v w hbalanced) :
    ∃ p : MvPolynomial (MatrixPairIndex n) ℂ,
      MvPolynomial.aeval (matrixPairEntries (gh₀.1.val, gh₀.2.val)) p ≠ 0 ∧
      ∀ gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
        MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0 →
          gh ∉ exceptionalParameters u v w hbalanced := by
  let Z : Set (Spec (CommRingCat.of (AmbientPairRing n))) :=
    ambientPairSchemeMap n ⁻¹' exceptionalParameterLocus u v w hbalanced
  have hZ : IsClosed Z := (isClosed_exceptionalParameterLocus u v w hbalanced).preimage
    (ambientPairSchemeMap n).continuous
  have hpoint (gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
      Matrix.GeneralLinearGroup (Fin n) ℂ) :
      ambientPairPoint gh (IsLocalRing.closedPoint ℂ) ∈ Z ↔
        gh ∈ exceptionalParameters u v w hbalanced := by
    change ambientPairSchemeMap n (ambientPairPoint gh (IsLocalRing.closedPoint ℂ)) ∈
      exceptionalParameterLocus u v w hbalanced ↔ _
    have heq := congrArg
      (fun k : Spec (CommRingCat.of ℂ) ⟶ pairScheme ℂ n => k (IsLocalRing.closedPoint ℂ))
      (ambientPairPoint_schemeMap gh)
    change ambientPairSchemeMap n (ambientPairPoint gh (IsLocalRing.closedPoint ℂ)) =
      pairPoint gh.1 gh.2 (IsLocalRing.closedPoint ℂ) at heq
    rw [heq]
    rfl
  have houtside : ambientPairPoint gh₀ (IsLocalRing.closedPoint ℂ) ∉ Z :=
    fun h => hgood ((hpoint gh₀).mp h)
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
  obtain ⟨r, hrI, hr⟩ : ∃ r ∈ I, ambientPairEvaluation gh₀ r ≠ 0 := by
    by_contra hnone
    apply houtside
    rw [hI]
    apply (ambientPairPoint_mem_zeroLocus_iff I gh₀).mpr
    intro r hrI
    by_contra hne
    exact hnone ⟨r, hrI, hne⟩
  obtain ⟨k, p, hp⟩ := IsLocalization.Away.surj (matrixPairDeterminantPolynomial n) r
  have heval (gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
      Matrix.GeneralLinearGroup (Fin n) ℂ) :
      ambientPairEvaluation gh r *
          (MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val))
            (matrixPairDeterminantPolynomial n)) ^ k =
        MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p := by
    have h := congrArg (ambientPairEvaluation gh) hp
    simpa only [map_mul, map_pow, ambientPairEvaluation_algebraMap] using h
  refine ⟨p, ?_, ?_⟩
  ·
    rw [← heval gh₀]
    exact mul_ne_zero hr
      (pow_ne_zero k (matrixPairDeterminantPolynomial.aeval_ne_zero gh₀))
  · intro gh hpne hbad
    have hz := (hpoint gh).mpr hbad
    rw [hI] at hz
    have hvanish := (ambientPairPoint_mem_zeroLocus_iff I gh).mp hz
    apply hpne
    exact (heval gh).symm.trans (by rw [hvanish r hrI, zero_mul])

/-- A nonzero matrix-entry polynomial excludes every exceptional invertible pair. -/
theorem exists_exceptionalPolynomial {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    ∃ p : MvPolynomial (MatrixPairIndex n) ℂ, p ≠ 0 ∧
      ∀ gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
        MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0 →
          gh ∉ exceptionalParameters u v w hbalanced := by
  obtain ⟨gh, hgood⟩ := exists_not_mem_exceptionalParameters u v w hbalanced
  obtain ⟨p, hp, hclassify⟩ := exists_exceptionalPolynomial_at u v w hbalanced gh hgood
  refine ⟨p, ?_, hclassify⟩
  intro hzero
  exact hp (by rw [hzero, map_zero])

end SchubertIntersections
