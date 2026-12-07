import SchubertSandwich.PolynomialSystems.Elimination.LocalRootMatching
import SchubertSandwich.PolynomialSystems.Elimination.RootDiskSeparation

/-! # Restricting a complex root match to its real roots -/

namespace PolynomialSystems

open Polynomial
open scoped ComplexConjugate

private theorem isRoot_conj_of_real (p : Polynomial ℝ) {z : ℂ}
    (hz : (p.map Complex.ofRealHom).IsRoot z) :
    (p.map Complex.ofRealHom).IsRoot (conj z) := by
  have h : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    apply RingHom.ext
    intro x
    simp
  rw [IsRoot, Polynomial.eval_map] at hz ⊢
  rw [← h, ← Polynomial.hom_eval₂]
  rw [hz, map_zero]

private theorem realRoot_iff_complexRoot (p : Polynomial ℝ) (y : ℝ) :
    p.IsRoot y ↔ (p.map Complex.ofRealHom).IsRoot (y : ℂ) := by
  rw [IsRoot, IsRoot, Polynomial.eval_map]
  change p.eval y = 0 ↔ p.eval₂ Complex.ofRealHom (Complex.ofRealHom y) = 0
  rw [Polynomial.eval₂_hom, map_eq_zero_iff _ Complex.ofReal_injective]

/-- The real roots correspond exactly to the complex roots with imaginary part zero. -/
noncomputable def realRootSubsetEquiv {p : Polynomial ℝ} (hp : p ≠ 0) :
    p.roots.toFinset ≃ {z : (p.map Complex.ofRealHom).roots.toFinset // z.val.im = 0} := by
  classical
  let f := Complex.ofRealHom
  have hp' : p.map f ≠ 0 := Polynomial.map_ne_zero hp
  let F : p.roots.toFinset → {z : (p.map f).roots.toFinset // z.val.im = 0} := fun y =>
    ⟨⟨(y.val : ℂ), Multiset.mem_toFinset.mpr ((mem_roots hp').mpr
      ((realRoot_iff_complexRoot p y.val).mp ((mem_roots hp).mp (Multiset.mem_toFinset.mp
        y.property))))⟩,
      Complex.ofReal_im _⟩
  apply Equiv.ofBijective F
  constructor
  · intro y y' h
    apply Subtype.ext
    exact Complex.ofReal_injective (congrArg (fun z : {z : (p.map f).roots.toFinset // z.val.im =
      0} =>
      z.val.val) h)
  · intro z
    have hz : (z.val.val.re : ℂ) = z.val.val := by
      apply Complex.ext
      · exact Complex.ofReal_re _
      · rw [Complex.ofReal_im, z.property]
    have hRoot : (p.map f).IsRoot (z.val.val.re : ℂ) :=
      hz.symm ▸ (mem_roots hp').mp (Multiset.mem_toFinset.mp z.val.property)
    refine ⟨⟨z.val.val.re, Multiset.mem_toFinset.mpr ((mem_roots hp).mpr
      ((realRoot_iff_complexRoot p _).mpr hRoot))⟩, ?_⟩
    exact Subtype.ext (Subtype.ext hz)

/-- A sufficiently close complex matching of roots of real polynomials
restricts to a matching of their real roots, with the same distance bound. -/
theorem exists_real_match_of_complex_match {p q : Polynomial ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    {r : ℝ}
    (hSep : ∀ a ∈ (p.map Complex.ofRealHom).roots.toFinset,
      ∀ b ∈ (p.map Complex.ofRealHom).roots.toFinset, a ≠ b → 2 * r < dist a b)
    (hSmall : ∀ a ∈ (p.map Complex.ofRealHom).roots.toFinset, a.im ≠ 0 → r < |a.im|)
    (e : (p.map Complex.ofRealHom).roots.toFinset ≃ (q.map Complex.ofRealHom).roots.toFinset)
    (he : ∀ a, dist (e a).val a.val < r) :
    ∃ f : p.roots.toFinset ≃ q.roots.toFinset, ∀ a, dist (f a).val a.val < r := by
  classical
  have hpq : q.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero hq
  have hRe (a : (p.map Complex.ofRealHom).roots.toFinset) :
      a.val.im = 0 ↔ (e a).val.im = 0 := by
    constructor
    · intro ha
      have hconj := Complex.conj_eq_iff_im.mpr ha
      let b := e a
      have hB : (q.map Complex.ofRealHom).IsRoot b.val := (mem_roots hpq).mp
        (Multiset.mem_toFinset.mp b.property)
      let b' : (q.map Complex.ofRealHom).roots.toFinset :=
        ⟨conj b.val, Multiset.mem_toFinset.mpr ((mem_roots hpq).mpr (isRoot_conj_of_real q hB))⟩
      have hdist : dist b'.val a.val < r := by
        change dist (conj b.val) a.val < r
        conv_lhs => rw [← hconj]
        rw [Complex.dist_conj_conj]
        exact he a
      exact Complex.conj_eq_iff_im.mp
        (congrArg Subtype.val (eq_matchedRoot_of_mem_disk hSep e he a b' hdist))
    · intro h
      by_contra ha
      have hnorm := Complex.abs_im_le_norm ((e a).val - a.val)
      rw [Complex.sub_im, h, zero_sub, abs_neg, ← dist_eq_norm] at hnorm
      exact (not_lt_of_ge hnorm) ((he a).trans (hSmall a.val a.property ha))
  let E := e.subtypeEquiv (p := fun a => a.val.im = 0) (q := fun b => b.val.im = 0) hRe
  let f := (realRootSubsetEquiv hp).trans (E.trans (realRootSubsetEquiv hq).symm)
  refine ⟨f, fun a => ?_⟩
  have hEq := congrArg (fun z : {z : (q.map Complex.ofRealHom).roots.toFinset // z.val.im = 0} =>
    z.val.val)
    ((realRootSubsetEquiv hq).apply_symm_apply (E (realRootSubsetEquiv hp a)))
  have hz : ((f a).val : ℂ) = (e (realRootSubsetEquiv hp a).val).val := hEq
  have hw : ((a.val : ℝ) : ℂ) = (realRootSubsetEquiv hp a).val.val := rfl
  have := he (realRootSubsetEquiv hp a).val
  rwa [← hz, ← hw, Complex.isometry_ofReal.dist_eq] at this

end PolynomialSystems
