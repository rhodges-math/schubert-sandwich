import SchubertSandwich.SchubertIntersections.PrincipalGoodParameters
import SchubertSandwich.SchubertIntersections.ExceptionalPolynomial

/-!
# Path connectedness of the good parameter base

Each good point has a principal polynomial neighborhood avoiding the bad
locus. Two such neighborhoods meet because their product is nonzero; joining
through their intersection connects every pair of good parameters.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert

/-- The complement of the algebraic exceptional locus is path connected. -/
theorem isPathConnected_goodParameters {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    IsPathConnected (exceptionalParameters u v w hbalanced)ᶜ := by
  obtain ⟨gh, hgh⟩ := exists_not_mem_exceptionalParameters u v w hbalanced
  refine ⟨gh, hgh, fun {kl} hkl => ?_⟩
  obtain ⟨p, hpg, hgoodp⟩ := exists_exceptionalPolynomial_at u v w hbalanced gh hgh
  obtain ⟨q, hqk, hgoodq⟩ := exists_exceptionalPolynomial_at u v w hbalanced kl hkl
  have hp : p ≠ 0 := by
    intro hzero
    exact hpg (by rw [hzero, map_zero])
  have hq : q ≠ 0 := by
    intro hzero
    exact hqk (by rw [hzero, map_zero])
  have hpathp := isPathConnected_polynomialParameterOpen hp
  have hpathq := isPathConnected_polynomialParameterOpen hq
  obtain ⟨mn, hmn⟩ :=
    (isPathConnected_polynomialParameterOpen (mul_ne_zero hp hq)).nonempty
  have hproduct : MvPolynomial.aeval (matrixPairEntries (mn.1.val, mn.2.val)) p *
      MvPolynomial.aeval (matrixPairEntries (mn.1.val, mn.2.val)) q ≠ 0 := by
    simpa only [polynomialParameterOpen, Set.mem_ofPred_eq, map_mul] using hmn
  have hmp : mn ∈ polynomialParameterOpen p := (mul_ne_zero_iff.mp hproduct).1
  have hmq : mn ∈ polynomialParameterOpen q := (mul_ne_zero_iff.mp hproduct).2
  have hsubp : polynomialParameterOpen p ⊆ (exceptionalParameters u v w hbalanced)ᶜ :=
    fun x hx => hgoodp x hx
  have hsubq : polynomialParameterOpen q ⊆ (exceptionalParameters u v w hbalanced)ᶜ :=
    fun x hx => hgoodq x hx
  exact ((hpathp.joinedIn gh hpg mn hmp).mono hsubp).trans
    ((hpathq.joinedIn mn hmq kl hqk).mono hsubq)

end SchubertIntersections
