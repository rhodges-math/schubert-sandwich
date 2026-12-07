import SchubertSandwich.SchubertPolynomials.Coinvariants.SymmetricIdeal
import SchubertSandwich.SchubertPolynomials.Divided.Basic
import Mathlib.RingTheory.Ideal.Maps

/-! # Signed permutations of polynomial variables

The substitution sending each variable to the negative of its permuted variable
is an algebra equivalence. It preserves the symmetric-generator ideal and
intertwines divided differences with the order of the root reversed.

## References

* I. G. Macdonald, *Notes on Schubert polynomials*, Chapter IV.
-/

namespace SchubertPolynomial

noncomputable section

open MvPolynomial
open scoped Classical

variable {σ R : Type*} [CommRing R]

/-- Permute all polynomial variables and change the sign of each variable. -/
def signedRename (R : Type*) [CommRing R] (e : Equiv.Perm σ) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (aeval fun i => -X (e i)) (aeval fun i => -X (e.symm i))
    (by ext i; simp) (by ext i; simp)

/-- A signed variable permutation sends the indexed variable to its negative image. -/
@[simp] theorem signedRename_X (e : Equiv.Perm σ) (i : σ) :
    signedRename R e (X i) = -X (e i) := by
  change aeval (fun j => -X (e j)) (X i) = -X (e i)
  exact aeval_X _ _

/-- A signed variable permutation fixes coefficient constants. -/
@[simp] theorem signedRename_C (e : Equiv.Perm σ) (r : R) :
    signedRename R e (C r) = C r := by
  change aeval (fun j => -X (e j)) (C r) = C r
  simp

/-- Signed variable permutation preserves the constant coefficient. -/
@[simp] theorem constantCoeff_signedRename (e : Equiv.Perm σ) (p : MvPolynomial σ R) :
    constantCoeff (signedRename R e p) = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i _ => simp only [map_mul, signedRename_X, map_neg, constantCoeff_X, neg_zero,
      mul_zero]

private theorem signedRename_swap (e : Equiv.Perm σ) (i j : σ)
    (p : MvPolynomial σ R) :
    signedRename R e (variableSwap R i j p) =
      variableSwap R (e i) (e j) (signedRename R e p) := by
  have he : (signedRename R e).toAlgHom.comp (variableSwap R i j).toAlgHom =
      (variableSwap R (e i) (e j)).toAlgHom.comp (signedRename R e).toAlgHom := by
    ext k
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      variableSwap, renameEquiv_apply, rename_X, signedRename_X, map_neg]
    congr 2
    by_cases hki : k = i
    · subst k; simp
    by_cases hkj : k = j
    · subst k; simp
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj,
      Equiv.swap_apply_of_ne_of_ne (e.injective.ne hki) (e.injective.ne hkj)]
  exact AlgHom.congr_fun he p

/-- Signed permutation intertwines divided differences with the root order reversed. -/
theorem divided_signedRename (e : Equiv.Perm σ) {i j : σ} (hij : i ≠ j)
    (p : MvPolynomial σ R) :
    variableDividedDifference R (e j) (e i) (signedRename R e p) =
      signedRename R e (variableDividedDifference R i j p) := by
  apply (variableDividedDifference_eq_iff (e.injective.ne hij.symm) _ _).mpr
  have he := congrArg (signedRename R e) (root_mul_variableDividedDifference hij p)
  simp only [map_mul, map_sub, signedRename_X, signedRename_swap] at he
  rw [variableSwap] at he
  rw [variableSwap, Equiv.swap_comm (e j) (e i)]
  simpa only [neg_sub_neg] using he

end

end SchubertPolynomial
