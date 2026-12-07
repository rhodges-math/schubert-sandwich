import SchubertSandwich.SchubertIntersections.IntersectionFibers
import SchubertSandwich.SchubertIntersections.MatrixPairCoordinates
import SchubertSandwich.SchubertIntersections.NonzeroLocus

/-!
# Connected principal opens of good matrix parameters

A nonzero polynomial in the matrix entries defines a nonempty path-connected
open of general-linear pairs. If that open avoids the exceptional locus, the
finite Schubert-intersection cardinality is constant throughout it.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert

/-- General-linear parameter pairs where one prescribed entry polynomial is nonzero. -/
def polynomialParameterOpen {n : ℕ} (p : MvPolynomial (MatrixPairIndex n) ℂ) :
    Set (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :=
  {gh | MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0}

/-- A nonzero entry polynomial gives a nonempty path-connected general-linear open. -/
theorem isPathConnected_polynomialParameterOpen {n : ℕ}
    {p : MvPolynomial (MatrixPairIndex n) ℂ} (hp : p ≠ 0) :
    IsPathConnected (polynomialParameterOpen p) := by
  let q := p * matrixPairDeterminantPolynomial n
  let S : Set (MatrixPairIndex n → ℂ) := {x | MvPolynomial.aeval x q ≠ 0}
  have hS : IsPathConnected S := by
    simpa only [S, MvPolynomial.aeval_eq_eval] using
      isPathConnected_nonzeroLocus (mul_ne_zero hp (matrixPairDeterminantPolynomial_ne_zero n))
  have hSD : S ⊆ invertiblePairEntryDomain n := by
    intro x hx
    have hproduct : MvPolynomial.aeval x p *
        MvPolynomial.aeval x (matrixPairDeterminantPolynomial n) ≠ 0 := by
      simpa only [S, q, Set.mem_ofPred_eq, map_mul] using hx
    have hdet := (mul_ne_zero_iff.mp hproduct).2
    rw [aeval_matrixPairDeterminantPolynomial] at hdet
    exact mul_ne_zero_iff.mp hdet
  have hpath := (hS.preimage_coe hSD).image
    (generalLinearPairCoordinatesHomeomorph n).symm.continuous
  have heq : (generalLinearPairCoordinatesHomeomorph n).symm ''
      ((Subtype.val : invertiblePairEntryDomain n → MatrixPairIndex n → ℂ) ⁻¹' S) =
        polynomialParameterOpen p := by
    rw [(generalLinearPairCoordinatesHomeomorph n).image_symm]
    ext gh
    change MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) q ≠ 0 ↔
      MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0
    rw [show q = p * matrixPairDeterminantPolynomial n from rfl, map_mul]
    constructor
    · exact fun h => (mul_ne_zero_iff.mp h).1
    · exact fun h => mul_ne_zero h
        (matrixPairDeterminantPolynomial.aeval_ne_zero gh)
  exact heq ▸ hpath

/-- The intersection cardinality is constant on any principal open of good parameters. -/
theorem schubertIntersectionCard_eq_on_open {n : ℕ}
    (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    {p : MvPolynomial (MatrixPairIndex n) ℂ} (hp : p ≠ 0)
    (hgood : polynomialParameterOpen p ⊆ (exceptionalParameters u v w hbalanced)ᶜ)
    {gh kl : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hgh : gh ∈ polynomialParameterOpen p) (hkl : kl ∈ polynomialParameterOpen p) :
    Nat.card (schubertIntersectionSet u v w gh) =
      Nat.card (schubertIntersectionSet u v w kl) := by
  let inclusion : polynomialParameterOpen p →
      ↥((exceptionalParameters u v w hbalanced)ᶜ) := fun x => ⟨x.val, hgood x.prop⟩
  have hc : Continuous inclusion := continuous_subtype_val.subtype_mk _
  have hlocal := (schubertIntersectionCard.locallyConstant u v w hbalanced).comp_continuous hc
  have : PathConnectedSpace (polynomialParameterOpen p) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_polynomialParameterOpen hp)
  exact hlocal.apply_eq_of_preconnectedSpace
    ⟨gh, hgh⟩ ⟨kl, hkl⟩

/-- Two principal good opens define the same finite intersection count. -/
theorem schubertIntersectionCard.eq_between_opens {n : ℕ}
    (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    {p q : MvPolynomial (MatrixPairIndex n) ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hgoodp : polynomialParameterOpen p ⊆ (exceptionalParameters u v w hbalanced)ᶜ)
    (hgoodq : polynomialParameterOpen q ⊆ (exceptionalParameters u v w hbalanced)ᶜ)
    {gh kl : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hgh : gh ∈ polynomialParameterOpen p) (hkl : kl ∈ polynomialParameterOpen q) :
    Nat.card (schubertIntersectionSet u v w gh) =
      Nat.card (schubertIntersectionSet u v w kl) := by
  obtain ⟨mn, hmn⟩ :=
    (isPathConnected_polynomialParameterOpen (mul_ne_zero hp hq)).nonempty
  have hproduct : MvPolynomial.aeval (matrixPairEntries (mn.1.val, mn.2.val)) p *
      MvPolynomial.aeval (matrixPairEntries (mn.1.val, mn.2.val)) q ≠ 0 := by
    simpa only [polynomialParameterOpen, Set.mem_ofPred_eq, map_mul] using hmn
  have hmp : mn ∈ polynomialParameterOpen p := (mul_ne_zero_iff.mp hproduct).1
  have hmq : mn ∈ polynomialParameterOpen q := (mul_ne_zero_iff.mp hproduct).2
  exact (schubertIntersectionCard_eq_on_open u v w hbalanced
    hp hgoodp hgh hmp).trans
    (schubertIntersectionCard_eq_on_open u v w hbalanced
      hq hgoodq hmq hkl)

end SchubertIntersections
