import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.RealRootMatching
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.RingTheory.Polynomial.Vieta

/-! # Finite indexed matchings of root multisets -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial Classical BigOperators

/-- Matching real or complex roots by their indices yields a multiset relation. -/
theorem multisetRel_of_indexEquiv {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    (f : ι ≃ κ) (a : ι → α) (b : κ → β) (r : α → β → Prop)
    (h : ∀ i, r (a i) (b (f i))) :
    Multiset.Rel r (univ.val.map a) (univ.val.map b) := by
  have he : (univ.val : Multiset κ) = (univ.val : Multiset ι).map f :=
    (Multiset.map_univ_val_equiv f).symm
  rw [he, Multiset.map_map, Multiset.rel_map]
  exact Multiset.rel_refl_of_refl_on fun i _ => h i

/-- The real root multiset is obtained by restricting the finite complex factor
indices and taking their real coordinates. -/
theorem realRoots_eq_mappedIndices {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    {p : ℝ[X]} (hfac : p.map Complex.ofRealHom = ∏ i, (X - C (roots i))) :
    p.roots = (univ.val : Multiset {i : ι // (roots i).im = 0}).map (fun i =>
      (roots i.val).re) := by
  have h : (p.map Complex.ofRealHom).roots = univ.val.map roots := by
    rw [hfac]
    let factor := fun z : ℂ => X - C z
    change ((univ.val.map (factor ∘ roots)).prod).roots = univ.val.map roots
    rw [← Multiset.map_map (f := roots) (g := factor), Polynomial.roots_multiset_prod_X_sub_C]
  rw [← complexification_real_roots p, h, Multiset.filter_map, Multiset.map_map]
  let present := fun i : ι => (roots i).im = 0
  change (univ.filter present).val.map (Complex.re ∘ roots) = _
  rw [← Finset.univ_val_map_subtype_val present, Multiset.map_map]
  rfl

end PolynomialSystems
