import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # An ordered germ extension with a positive infinitesimal -/

namespace RealAlgebraicSets

open Filter Polynomial Set

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private abbrev PositiveIndex := {x : K // 0 < x}

local instance : Nonempty (PositiveIndex K) := ⟨⟨1, zero_lt_one⟩⟩

local instance : NoBotOrder (PositiveIndex K) where
  exists_not_ge x := ⟨⟨x.val / 2, div_pos x.property zero_lt_two⟩,
    not_le_of_gt (div_lt_self x.property one_lt_two)⟩

private noncomputable def positiveUltrafilter : Ultrafilter (PositiveIndex K) :=
  Ultrafilter.of atBot

private theorem positiveUltrafilter_le_atBot :
    (positiveUltrafilter K : Filter (PositiveIndex K)) ≤ atBot :=
  Ultrafilter.of_le atBot

/-- An ordered field of germs over positive parameters tending to zero. -/
abbrev InfinitesimalGerm := Germ (positiveUltrafilter K : Filter (PositiveIndex K)) K

/-- The old field embeds as the constant germs. -/
noncomputable def constantGerm : K →+* InfinitesimalGerm K where
  toFun := Germ.const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The germ of the positive parameter is infinitesimal over the old field. -/
noncomputable def positiveInfinitesimal : InfinitesimalGerm K :=
  ((Subtype.val : PositiveIndex K → K) : InfinitesimalGerm K)

/-- The germ of the positive parameter is positive in the extension field. -/
theorem positiveInfinitesimal_pos : 0 < positiveInfinitesimal K :=
  Germ.coe_pos.mpr (Eventually.of_forall fun i => i.property)

/-- The chosen infinitesimal is below every positive constant from the old field. -/
theorem positiveInfinitesimal_lt_constantGerm {r : K} (hr : 0 < r) :
    positiveInfinitesimal K < constantGerm K r := by
  apply Germ.coe_lt.mpr
  have h : ∀ᶠ i : PositiveIndex K in atBot, i < ⟨r, hr⟩ := eventually_lt_atBot _
  exact positiveUltrafilter_le_atBot K h

private theorem eval₂_positiveInfinitesimal (p : Polynomial K) :
    p.eval₂ (constantGerm K) (positiveInfinitesimal K) =
      ((fun i : PositiveIndex K => p.eval i.val) : InfinitesimalGerm K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add, hp, hq, eval_add]
    rfl
  | monomial n a =>
    simp only [eval₂_monomial, eval_monomial]
    rfl

/-- Nonzero polynomials over the old field do not vanish at the positive
infinitesimal. Thus adjoining it gives a copy of the rational function field. -/
theorem eval₂_positiveInfinitesimal_ne_zero (p : Polynomial K) (hp : p ≠ 0) :
    p.eval₂ (constantGerm K) (positiveInfinitesimal K) ≠ 0 := by
  rw [eval₂_positiveInfinitesimal]
  intro hz
  have hz' : ∀ᶠ i : PositiveIndex K in positiveUltrafilter K, p.eval i.val = 0 := Germ.coe_eq.mp hz
  have hf : {i : PositiveIndex K | p.IsRoot i.val}.Finite :=
    (finite_setOfPred_isRoot hp).preimage Subtype.val_injective.injOn
  have havoid : ∀ᶠ i : PositiveIndex K in positiveUltrafilter K, p.eval i.val ≠ 0 :=
    (positiveUltrafilter_le_atBot K).trans atBot_le_cofinite hf.compl_mem_cofinite
  obtain ⟨i, hi₀, hi₁⟩ := (hz'.and havoid).exists
  exact hi₁ hi₀

end RealAlgebraicSets
