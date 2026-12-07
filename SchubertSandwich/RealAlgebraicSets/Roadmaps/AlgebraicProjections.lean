import Mathlib.Algebra.Polynomial.Roots
import SchubertSandwich.RealAlgebraicSets.Roadmaps.LevelCrossings

/-! # Variation of algebraic real functions

A nonzero bivariate equation bounding the graph gives a finite bound
on each level fiber outside the roots of a coefficient polynomial.
-/

namespace RealAlgebraicSets

open MeasureTheory Polynomial Set
open scoped ENNReal

/-- A continuous real coordinate of bounded range satisfying a nonzero
polynomial relation has bounded variation. Use the degree of the relation
in the path parameter, with coefficients depending on the coordinate. -/
theorem eVariationOn_le_of_polynomial_relation {f : ℝ → ℝ} {a b lo hi : ℝ}
    (p : Polynomial (Polynomial ℝ)) (hp : p ≠ 0) (hf : ContinuousOn f (Icc a b))
    (himage : MapsTo f (Icc a b) (Icc lo hi))
    (hgraph : ∀ t ∈ Icc a b, (p.map (evalRingHom (f t))).eval t = 0) :
    eVariationOn f (Icc a b) ≤ (p.natDegree : ℝ≥0∞) * ENNReal.ofReal (hi - lo) := by
  classical
  apply eVariationOn_le_of_level_fibers hf himage
  have hp' : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have haefin : ∀ᵐ level : ℝ ∂volume, level ∉ p.leadingCoeff.roots.toFinset :=
    (p.leadingCoeff.roots.toFinset.finite_toSet.countable.ae_notMem volume)
  filter_upwards [haefin] with level hl
  let q := p.map (evalRingHom level)
  have hq : q ≠ 0 := by
    intro hz
    apply hl
    rw [Multiset.mem_toFinset, mem_roots hp']
    have hc := congrArg (fun g : Polynomial ℝ => g.coeff p.natDegree) hz
    simpa [q, coeff_map, coeff_natDegree, IsRoot] using hc
  let hit (x : {t : ℝ // t ∈ Icc a b ∧ f t = level}) : q.roots.toFinset :=
    ⟨x.val, by
      rw [Multiset.mem_toFinset, mem_roots hq]
      change (p.map (evalRingHom level)).eval x.val = 0
      simpa only [x.property.2] using hgraph x.val x.property.1⟩
  have hinj : Function.Injective hit := by
    intro x y h
    have h' : (hit x).val = (hit y).val := congrArg Subtype.val h
    exact Subtype.ext h'
  refine (ENat.card_le_card_of_injective hinj).trans ?_
  have hc : q.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots_map_le_natDegree (f := evalRingHom level) p)
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe]
  exact_mod_cast hc

end RealAlgebraicSets
