import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.ChildMatching
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.RealConePartition

/-! # Match the real roots of both rounded children -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial Classical ComplexConjugate

/-- A close matching of conjugate-invariant roots also matches their real-root
multisets with the same error bound. -/
theorem realChildRoots_match {ι : Type*} [Fintype ι] (source : ι → ℂ) (conjugateIndex : ι → ι)
    (hconj : ∀ i, source (conjugateIndex i) = conj (source i)) (hinj : Function.Injective source)
    {q : ℝ[X]} (hq : q.Monic) (f : ι ≃ Fin (q.map Complex.ofRealHom).natDegree) {ε : ℝ}
    (hclose : ∀ i, ‖source i - complexRootEnumeration (q.map Complex.ofRealHom) (f i)‖ < ε)
    (hsep : ∀ i j, i ≠ j → 2 * ε ≤ ‖source i - source j‖) :
    Multiset.Rel (fun x y : ℝ => |x - y| ≤ ε)
      ((univ.val : Multiset {i : ι // (source i).im = 0}).map fun i => (source i.val).re)
        q.roots := by
  let Q := q.map Complex.ofRealHom
  let target := complexRootEnumeration Q
  obtain ⟨targetConj, ht⟩ := complexRootEnumeration_reflection hq.ne_zero
  obtain ⟨e, he⟩ := matching_realRootEquiv source target f conjugateIndex targetConj hconj ht
    hinj hclose hsep
  have hf : q.map Complex.ofRealHom = ∏ i, (X - C (target i)) :=
    complexRootEnumeration_factor (hq.map Complex.ofRealHom)
  rw [realRoots_eq_mappedIndices target hf]
  exact multisetRel_of_indexEquiv e (fun i => (source i.val).re) (fun i => (target i.val).re)
    (fun x y => |x - y| ≤ ε) (fun i => (he i).le)

/-- Real roots partition between the two balanced factors and each is
matched with the corresponding rounded child. -/
theorem realSplitChildren_match {ι : Type*} [Fintype ι] (roots : ι → ℂ) (reflect : ι → ι)
    (hconj : ∀ i, roots (reflect i) = conj (roots i)) (hinj : Function.Injective roots)
    {p : ℝ[X]} (hfac : p.map Complex.ofRealHom = ∏ i, (X - C (roots i)))
    {x slope ε : ℝ} (hγ : 0 < slope) (hcenter : ∀ i, (roots i).im = 0 → (roots i).re ≠ x)
    (hsep : ∀ i j, i ≠ j → 2 * ε ≤ ‖roots i - roots j‖)
    (child : Bool → ℝ[X]) (hmonic : ∀ side, (child side).Monic)
    (hmatch : ∀ side,
      let S := {i : ι // splittingCone side x slope (roots i)}
      let q := (child side).map Complex.ofRealHom
      ∃ f : S ≃ Fin q.natDegree, ∀ i,
        ‖roots i.val - complexRootEnumeration q (f i)‖ < ε) :
    Multiset.Rel (fun x y : ℝ => |x - y| ≤ ε) p.roots ((child false).roots + (child
      true).roots) := by
  let real := fun i : ι => (roots i).im = 0
  let read := fun i : ι => (roots i).re
  let part := fun side i => splittingCone side x slope (roots i)
  let source := fun side => ((univ.val : Multiset ι).filter fun i => real i ∧ part side i).map read
  have hm (side : Bool) : Multiset.Rel (fun x y : ℝ => |x - y| ≤ ε)
      (source side) (child side).roots := by
    let S := {i : ι // part side i}
    let value := fun i : S => roots i.val
    let r := fun i : S => (⟨reflect i.val, by
      change splittingCone side x slope (roots (reflect i.val))
      rw [hconj, splittingCone_conj]
      exact i.property⟩ : S)
    obtain ⟨f, hf⟩ := hmatch side
    have ht := realChildRoots_match value r (fun i => hconj i.val)
      (fun i j h => Subtype.ext (hinj h)) (hmonic side) f hf
      (fun i j hij => hsep i.val j.val (fun h => hij (Subtype.ext h)))
    rw [show (univ.val : Multiset {i : S // (value i).im = 0}).map
      (fun i => (value i.val).re) = source side from map_realConeIndices roots side x slope] at ht
    exact ht
  have h := (hm false).add (hm true)
  have hp : p.roots = source false + source true := by
    rw [realRoots_eq_mappedIndices roots hfac]
    change (univ.val : Multiset {i : ι // real i}).map (Subtype.restrict real read) =
      source false + source true
    rw [Finset.univ_val_map_subtype_restrict read real]
    change (univ.val.filter real).map read = (univ.val.filter (fun i => real i ∧ part false
      i)).map read +
      (univ.val.filter (fun i => real i ∧ part true i)).map read
    rw [← Multiset.map_add]
    exact congrArg (Multiset.map read) (realIndices_splitPartition roots hγ hcenter).symm
  rwa [← hp] at h

end PolynomialSystems
