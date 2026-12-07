import SchubertSandwich.SchubertPolynomials.Products.SignedCoefficientPaths
import SchubertSandwich.SchubertPolynomials.Coinvariants.FiniteArtinLift
import SchubertSandwich.SchubertPolynomials.Products.Constants

/-! # Finite staircase construction and coordinate extraction

The canonical execution words construct the finite Schubert representatives
from the finite staircase, and their constant-term extraction gives the
supported integer structure constant.
-/

namespace SchubertPolynomial

open FinitaryPerm

/-- Renaming the finite staircase vector gives the positive-indexed staircase monomial. -/
theorem initialRename_staircaseVector {R : Type*} [CommRing R] (n : ℕ) :
    initialRename R n (exponentVectorMonomial R (fun i : Fin n => n - 1 - i.val)) =
      staircaseMonomial R n := by
  classical
  have hinj : Function.Injective (fun i : Fin n => (positiveIndex n i).val) :=
    fun i j hij => (positiveIndex n).injective (Subtype.ext hij)
  have he : Finsupp.mapDomain (fun i : Fin n => (positiveIndex n i).val)
      (Finsupp.equivFunOnFinite.symm (fun i : Fin n => n - 1 - i.val)) =
        staircaseExponent n := by
    ext j
    by_cases hj : (j : ℕ) ≤ n
    · obtain ⟨i, hi⟩ := (positiveIndex n).surjective ⟨j, hj⟩
      have hv : (positiveIndex n i).val = j := congrArg Subtype.val hi
      rw [← hv, Finsupp.mapDomain_apply_of_injective hinj, staircaseExponent_apply]
      simp only [Finsupp.coe_equivFunOnFinite_symm, positiveIndex_val]
      omega
    · have hnot : j ∉ Set.range (fun i : Fin n => (positiveIndex n i).val) := by
        rintro ⟨i, rfl⟩
        exact hj (positiveIndex n i).property
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, staircaseExponent_apply]
      omega
  rw [initialRename, exponentVectorMonomial, MvPolynomial.rename_monomial, he]
  rfl

/-- The finite Schubert representative is the canonical relative-longest word on the staircase. -/
theorem finiteSchubert_eq_coefficientDDWord {R : Type*} [CommRing R] {n : ℕ}
    (u : Equiv.Perm (Fin n)) :
    finiteSchubert R n u =
      finiteWordDividedDifference R (coefficientDDWord (u⁻¹ * Fin.revPerm)).reverse
        (exponentVectorMonomial R (fun i : Fin n => n - 1 - i.val)) := by
  apply initialRename_injective n
  rw [initialRename_finiteSchubert]
  have hword : IsReducedWord ((ofFinite n u)⁻¹ * longestElement n)
      ((coefficientDDWord (u⁻¹ * Fin.revPerm)).reverse.map adjacentLetter) := by
    have hrelative : ofFinite n (u⁻¹ * Fin.revPerm) =
        (ofFinite n u)⁻¹ * longestElement n := by
      rw [ofFinite_mul, ofFinite_inv, longestElement]
    rw [← hrelative]
    exact coefficientDDWord_reduced (u⁻¹ * Fin.revPerm)
  rw [← ambientSchubert_eq_schubert _ (isSupported_ofFinite n u),
    ambientSchubert_eq_word n (ofFinite n u) _ hword,
    ← initialRename_staircaseVector]
  change wordDividedDifference R
    ((coefficientDDWord (u⁻¹ * Fin.revPerm)).reverse.map
      (fun a => (positiveIndex n a.left).val)) (initialRename R n _) = _
  rw [initialRename_wordDividedDifference]

/-- The finite execution word extracts the supported integer product coefficient
at its constant term. -/
theorem structureConst_eq_finite_extraction {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    structureConst (ofFinite n u) (ofFinite n v) (ofFinite n w) =
      MvPolynomial.constantCoeff
        (finiteWordDividedDifference ℤ (coefficientDDWord w).reverse
          (finiteSchubert ℤ n u * finiteSchubert ℤ n v)) := by
  rw [structureConst_eq_functional, schubertFunctional_apply,
    permutationDividedDifference_eq _ (coefficientDDWord_reduced w)]
  rw [← initialRename_finiteSchubert n u, ← initialRename_finiteSchubert n v,
    ← map_mul]
  change MvPolynomial.constantCoeff (wordDividedDifference ℤ
    ((coefficientDDWord w).reverse.map (fun a => (positiveIndex n a.left).val))
      (initialRename ℤ n _)) = _
  rw [initialRename_wordDividedDifference]
  exact MvPolynomial.constantCoeff_rename _ _

end SchubertPolynomial
