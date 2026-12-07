import SchubertSandwich.RealAlgebraicSets.Roadmaps.AlgebraicRelation
import SchubertSandwich.RealAlgebraicSets.Roadmaps.InfinitesimalBounds
import SchubertSandwich.RealAlgebraicSets.Roadmaps.PolynomialRootSeparation

/-! # Standard parts in the algebraic infinitesimal extension

After removing powers of the infinitesimal from an algebraic relation,
the remaining constant-in-parameter polynomial has infinitesimal value
at the given bounded coordinate. Separation from its real roots would
give a positive lower bound, so one root is the standard part.
-/

namespace RealAlgebraicSets

open Polynomial Filter

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L] [Algebra K L]

/-- A bounded element algebraic over the field of one infinitesimal lies
infinitesimally close to an element of the old field. -/
theorem exists_standardPart_of_isAlgebraic (hK : HasQuadraticFactors K)
    (hf : StrictMono (algebraMap K L)) {ε x : L} (hε : InfinitesimalOver (algebraMap K L) ε)
    (hε₀ : ε ≠ 0) (hx : IsAlgebraic (IntermediateField.adjoin K {ε}) x)
    (hbound : BoundedOver (algebraMap K L) x) :
    ∃ r : K, InfinitesimalOver (algebraMap K L) (x - algebraMap K L r) := by
  obtain ⟨q, hq₀, hq⟩ := exists_normalized_infinitesimal_relation hε₀ hx
  let p := q.coeff 0
  obtain ⟨r, hr⟩ := (X_dvd_iff (f := q - C p)).mpr (by simp [p])
  have hsmall : InfinitesimalOver (algebraMap K L) (p.eval₂ (algebraMap K L) x) := by
    have heq := congrArg (aevalAeval x ε) hr
    simp only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, hq, zero_sub, aeval_def] at heq
    have hp : p.eval₂ (algebraMap K L) x = -(ε * r.aevalAeval x ε) := by
      simpa only [neg_neg] using congrArg Neg.neg heq
    rw [hp]
    exact (hε.mul_bounded hf (hbound.aevalAeval hf hε.bounded r)).neg
  obtain ⟨r, _, hr⟩ := exists_root_infinitesimally_close hK (algebraMap K L) hf hq₀ x hsmall
  exact ⟨r, hr⟩

omit [IsRealClosed K] in
private theorem standardPart_unique (hf : StrictMono (algebraMap K L)) {x : L} {a b : K}
    (ha : InfinitesimalOver (algebraMap K L) (x - algebraMap K L a))
    (hb : InfinitesimalOver (algebraMap K L) (x - algebraMap K L b)) : a = b := by
  by_contra hab
  have h := ha.add hb.neg
  have heq : (x - algebraMap K L a) + -(x - algebraMap K L b) = algebraMap K L (b - a) := by
    rw [map_sub]
    ring
  rw [heq] at h
  have hp : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
  have hs := h |b - a| hp
  rcases le_total 0 (b - a) with hpos | hneg
  · rw [abs_of_nonneg hpos, abs_of_nonneg (by simpa using hf.monotone hpos)] at hs
    exact (lt_irrefl _) hs
  · rw [abs_of_nonpos hneg, abs_of_nonpos (by simpa using hf.monotone hneg), map_neg] at hs
    exact (lt_irrefl _) hs

/-- The unique standard part of a bounded point in the one-parameter real
algebraic extension. The assertion is about the underlying ordered germ. -/
theorem existsUnique_infinitesimal_standardPart (hK : HasQuadraticFactors K)
    {x : InfinitesimalField K}
    (hx : BoundedOver (constantGerm K) (x : InfinitesimalGerm K)) :
    ∃! r : K, InfinitesimalOver (constantGerm K) ((x : InfinitesimalGerm K) - constantGerm K r)
      := by
  have hf : StrictMono (constantGerm K) := fun _ _ h => Germ.coe_lt.mpr (.of_forall fun _ => h)
  have hε₀ := positiveInfinitesimal_pos K
  have hε : InfinitesimalOver (constantGerm K) (positiveInfinitesimal K) := by
    intro r hr
    simpa [abs_of_pos hε₀] using positiveInfinitesimal_lt_constantGerm K hr
  obtain ⟨r, hr⟩ := exists_standardPart_of_isAlgebraic hK hf hε hε₀.ne'
    (mem_algebraicClosure_iff.mp x.property) hx
  exact ⟨r, hr, fun r' hr' => standardPart_unique hf hr' hr⟩

end RealAlgebraicSets
