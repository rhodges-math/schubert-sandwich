import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.Pairing
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.MultisetMatching
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The accepted coordinate pairs in index order -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial Classical

/-- Enumerate the two coordinate banks in product index order. -/
noncomputable def rationalPairIndices {xCount yCount : ℕ} (p : ℤ[X])
    (re : Fin xCount → ℚ) (im : Fin yCount → ℚ) (threshold : ℚ) :
    List (Fin xCount × Fin yCount) :=
  (List.ofFn (finProdFinEquiv.symm : Fin (xCount * yCount) → Fin xCount × Fin yCount)).filter
    (fun j => decide (rationalPairNormSquare p (re j.1) (im j.2) < threshold ^ 2))

/-- The ordered enumeration lists exactly the accepted pairs, once each. -/
theorem rationalPairIndices_multiset {xCount yCount : ℕ} (p : ℤ[X])
    (re : Fin xCount → ℚ) (im : Fin yCount → ℚ) (threshold : ℚ) :
    (rationalPairIndices p re im threshold : Multiset (Fin xCount × Fin yCount)) =
      (rationalAcceptedPairs p re im threshold).val := by
  have hn : (rationalPairIndices p re im threshold).Nodup :=
    (List.nodup_ofFn.mpr finProdFinEquiv.symm.injective).filter _
  apply (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hn) (rationalAcceptedPairs p re im
    threshold).nodup).mpr
  intro j
  simp only [Multiset.mem_coe, rationalPairIndices, List.mem_filter, List.mem_ofFn,
    decide_eq_true_eq, rationalAcceptedPairs, Finset.mem_val, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨finProdFinEquiv j, finProdFinEquiv.symm_apply_apply j⟩, h⟩

/-- Read the rational complex values in the accepted order. -/
noncomputable def rationalPairList {xCount yCount : ℕ} (p : ℤ[X])
    (re : Fin xCount → ℚ) (im : Fin yCount → ℚ) (threshold : ℚ) : List GaussianRational :=
  (rationalPairIndices p re im threshold).map (fun j => ⟨re j.1, im j.2⟩)

/-- An index matching transfers through the fixed accepted ordering. -/
theorem rationalPairList_rel {n xCount yCount : ℕ} (p : ℤ[X]) (roots : Fin n → ℂ)
    (re : Fin xCount → ℚ) (im : Fin yCount → ℚ) (threshold : ℚ)
    (lead : ℂ) (hlead : lead ≠ 0)
    (hfac : p.map (Int.castRingHom ℂ) = C lead * ∏ i, (X - C (roots i)))
    (f : Fin n ≃ {j // j ∈ rationalAcceptedPairs p re im threshold}) {ε : ℝ}
    (hmatch : ∀ i, ‖(⟨re (f i).val.1, im (f i).val.2⟩ : ℂ) - roots i‖ ≤ ε) :
    Multiset.Rel (fun x y : ℂ => ‖y - x‖ ≤ ε) (p.map (Int.castRingHom ℂ)).roots
      ((rationalPairList p re im threshold).map GaussianRational.toComplex : Multiset ℂ) := by
  let A := rationalAcceptedPairs p re im threshold
  let val := fun j : Fin xCount × Fin yCount => (⟨re j.1, im j.2⟩ : GaussianRational)
  let value := GaussianRational.toComplex ∘ val
  have hs : (p.map (Int.castRingHom ℂ)).roots = univ.val.map roots := by
    rw [hfac, roots_C_mul _ hlead]
    let factor := fun z : ℂ => X - C z
    change ((univ.val.map (factor ∘ roots)).prod).roots = univ.val.map roots
    rw [← Multiset.map_map (f := roots) (g := factor), Polynomial.roots_multiset_prod_X_sub_C]
  have hz (j : Fin xCount × Fin yCount) : value j = (⟨re j.1, im j.2⟩ : ℂ) := by
    apply Complex.ext <;> simp [value, val]
  have ht : ((rationalPairList p re im threshold).map GaussianRational.toComplex : Multiset ℂ) =
      A.val.map value := by
    unfold rationalPairList
    rw [List.map_map, ← Multiset.map_coe]
    exact congrArg (Multiset.map value) (rationalPairIndices_multiset p re im threshold)
  rw [hs, ht]
  have h : (univ.val : Multiset {j // j ∈ A}).map (Subtype.restrict (· ∈ A) value) =
      A.val.map value := by
    rw [Finset.univ_val_map_subtype_restrict value (· ∈ A)]
    congr 2
    ext j
    simp
  rw [← h]
  exact multisetRel_of_indexEquiv f roots (fun i => value i.val)
    (fun x y => ‖y - x‖ ≤ ε) (fun i => by rw [hz]; exact hmatch i)

end PolynomialSystems
