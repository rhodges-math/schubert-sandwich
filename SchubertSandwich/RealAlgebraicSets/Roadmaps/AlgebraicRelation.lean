import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Localization.Integral
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RelativeRealClosure

/-! # Specializing a relation at the infinitesimal parameter

Clear the common denominator in the rational function field and then
remove the largest power of the parameter that divides the bivariate
relation. The resulting constant coefficient in the parameter is a
nonzero polynomial over the old field.
-/

namespace RealAlgebraicSets

open Polynomial Filter
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Specialization in both variables is iterated polynomial evaluation. -/
theorem aevalAeval_eq_eval₂_aeval (z x : L) (p : Polynomial (Polynomial K)) :
    p.aevalAeval z x = p.eval₂ (aeval z).toRingHom x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, eval₂_add, hp, hq]
  | monomial n c => simp [← C_mul_X_pow_eq_monomial]

/-- Algebraicity over the field of one parameter gives a nonzero polynomial
relation in that parameter and the algebraic element. -/
theorem exists_bivariate_relation_of_adjoin {z x : L}
    (hx : IsAlgebraic (IntermediateField.adjoin K {z}) x) :
    ∃ p : Polynomial (Polynomial K), p ≠ 0 ∧ p.aevalAeval z x = 0 := by
  let A := Algebra.adjoin K {z}
  let F := IntermediateField.adjoin K {z}
  let α : Polynomial K →ₐ[K] A := (Polynomial.aeval z).codRestrict A (fun u => by
    change (Polynomial.aeval z) u ∈ Algebra.adjoin K {z}
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨u, rfl⟩)
  have hα : Function.Surjective α := by
    intro a
    have ha : (a : L) ∈ A := a.property
    change (a : L) ∈ Algebra.adjoin K {z} at ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨p, hp⟩ := ha
    exact ⟨p, Subtype.ext hp⟩
  obtain ⟨q, hq, heq⟩ := (IsFractionRing.isAlgebraic_iff A F L).mpr hx
  obtain ⟨p, hp⟩ := Polynomial.map_surjective (f := α.toRingHom) hα q
  refine ⟨p, ?_, ?_⟩
  · rintro rfl
    exact hq (by simpa using hp.symm)
  · have hcomp : (algebraMap A L).comp α.toRingHom = (Polynomial.aeval z).toRingHom := by
      apply RingHom.ext
      intro u
      rfl
    rw [aeval_def, ← hp, eval₂_map] at heq
    rw [aevalAeval_eq_eval₂_aeval, ← hcomp]
    exact heq

/-- Remove the highest common power of the second variable without losing
the relation at a nonzero value of that variable. -/
theorem exists_reduced_bivariate_relation {x z : L} (hz : z ≠ 0)
    {p : Polynomial (Polynomial K)} (hp : p ≠ 0) (heq : p.aevalAeval x z = 0) :
    ∃ q : Polynomial (Polynomial K), q.coeff 0 ≠ 0 ∧ q.aevalAeval x z = 0 := by
  let n := p.natTrailingDegree
  obtain ⟨q, hq⟩ := (X_pow_dvd_iff (n := n)).mpr fun j hj =>
    coeff_eq_zero_of_lt_natTrailingDegree hj
  have hcoef : p.coeff n = q.coeff 0 := by
    nth_rw 1 [hq]
    simpa using coeff_X_pow_mul q n 0
  refine ⟨q, hcoef ▸ (coeff_natTrailingDegree_ne_zero.mpr hp), ?_⟩
  rw [hq, map_mul, map_pow, aevalAeval_Y] at heq
  exact (mul_eq_zero.mp heq).resolve_left (pow_ne_zero _ hz)

/-- An algebraic element has a relation whose coefficient at zero in the
parameter is a nonzero polynomial over the base field. -/
theorem exists_normalized_infinitesimal_relation {z x : L} (hz : z ≠ 0)
    (hx : IsAlgebraic (IntermediateField.adjoin K {z}) x) :
    ∃ q : Polynomial (Polynomial K), q.coeff 0 ≠ 0 ∧ q.aevalAeval x z = 0 := by
  obtain ⟨p, hp, heq⟩ := exists_bivariate_relation_of_adjoin hx
  apply exists_reduced_bivariate_relation hz (p := Bivariate.swap p)
  · intro hz
    exact hp (Bivariate.swap.injective (hz.trans Bivariate.swap.map_zero.symm))
  · simpa only [Bivariate.aevalAeval_swap] using heq

end RealAlgebraicSets
