import SchubertSandwich.RealAlgebraicSets.Roadmaps.AlgebraicStandardPart

/-! # Standard part is a ring homomorphism on bounded algebraic germs

Addition and multiplication preserve the infinitesimal errors. Uniqueness
of standard part then gives the ring laws and preserves the old field.
-/

namespace RealAlgebraicSets

open Filter

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem constantGerm_strictMono : StrictMono (constantGerm K) :=
  fun _ _ hab => Germ.coe_lt.mpr (Eventually.of_forall fun _ => hab)

/-- Bounded algebraic elements form a subring of the real infinitesimal field. -/
noncomputable def boundedInfinitesimalSubring (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : Subring (InfinitesimalField K) where
  carrier := {x | BoundedOver (constantGerm K) (x : InfinitesimalGerm K)}
  zero_mem' := by
    refine ⟨1, zero_lt_one, ?_⟩
    simp
  one_mem' := by
    change BoundedOver (constantGerm K) (1 : InfinitesimalGerm K)
    simpa only [map_one] using BoundedOver.map (constantGerm_strictMono (K := K)) 1
  add_mem' ha hb := ha.add hb
  mul_mem' ha hb := ha.mul hb
  neg_mem' := by
    intro x hx
    obtain ⟨b, hb, hbound⟩ := hx
    refine ⟨b, hb, ?_⟩
    change |-(x : InfinitesimalGerm K)| ≤ constantGerm K b
    simpa only [abs_neg] using hbound

section RealClosed

variable [IsRealClosed K]

private noncomputable def standardPartValue (hK : HasQuadraticFactors K)
    (x : boundedInfinitesimalSubring K) : K :=
  (existsUnique_infinitesimal_standardPart hK x.property).choose

private theorem standardPartValue_spec (hK : HasQuadraticFactors K)
    (x : boundedInfinitesimalSubring K) :
    InfinitesimalOver (constantGerm K)
      ((x.val : InfinitesimalGerm K) - constantGerm K (standardPartValue hK x)) :=
  (existsUnique_infinitesimal_standardPart hK x.property).choose_spec.1

private theorem standardPartValue_eq_of_infinitesimal (hK : HasQuadraticFactors K)
    (x : boundedInfinitesimalSubring K) (r : K)
    (h : InfinitesimalOver (constantGerm K) ((x.val : InfinitesimalGerm K) - constantGerm K r)) :
    standardPartValue hK x = r :=
  ((existsUnique_infinitesimal_standardPart hK x.property).choose_spec.2 r h).symm

/-- The standard part from bounded algebraic germs to the old field. -/
noncomputable def infinitesimalStandardPart (hK : HasQuadraticFactors K) :
    boundedInfinitesimalSubring K →+* K where
  toFun := standardPartValue hK
  map_zero' := by
    apply standardPartValue_eq_of_infinitesimal
    intro r hr
    change |(0 : InfinitesimalGerm K) - constantGerm K 0| < constantGerm K r
    simpa only [map_zero, sub_self, abs_zero] using constantGerm_strictMono (K := K) hr
  map_one' := by
    apply standardPartValue_eq_of_infinitesimal
    intro r hr
    change |(1 : InfinitesimalGerm K) - constantGerm K 1| < constantGerm K r
    simpa only [map_one, sub_self, abs_zero, map_zero] using constantGerm_strictMono (K := K) hr
  map_add' x y := by
    apply standardPartValue_eq_of_infinitesimal
    have h := (standardPartValue_spec hK x).add (standardPartValue_spec hK y)
    change InfinitesimalOver (constantGerm K)
      ((x.val : InfinitesimalGerm K) + y.val -
        constantGerm K (standardPartValue hK x + standardPartValue hK y))
    rw [map_add, add_sub_add_comm]
    exact h
  map_mul' x y := by
    apply standardPartValue_eq_of_infinitesimal
    change InfinitesimalOver (constantGerm K)
      ((x.val : InfinitesimalGerm K) * y.val -
        constantGerm K (standardPartValue hK x * standardPartValue hK y))
    rw [map_mul]
    let f := constantGerm K
    have h₁ := (standardPartValue_spec hK x).mul_bounded constantGerm_strictMono y.property
    have h₂ := (standardPartValue_spec hK y).mul_bounded constantGerm_strictMono
      (BoundedOver.map constantGerm_strictMono (standardPartValue hK x))
    have heq : (x.val : InfinitesimalGerm K) * y.val - f (standardPartValue hK x) *
        f (standardPartValue hK y) =
        ((x.val : InfinitesimalGerm K) - f (standardPartValue hK x)) * y.val +
        ((y.val : InfinitesimalGerm K) - f (standardPartValue hK y)) * f (standardPartValue hK x)
          := by
      ring
    rw [heq]
    exact h₁.add h₂

/-- A bounded algebraic germ differs infinitesimally from its standard part. -/
theorem infinitesimalStandardPart_spec (hK : HasQuadraticFactors K)
    (x : boundedInfinitesimalSubring K) :
    InfinitesimalOver (constantGerm K)
      ((x.val : InfinitesimalGerm K) - constantGerm K (infinitesimalStandardPart hK x)) :=
  standardPartValue_spec hK x

/-- Standard part preserves the order of bounded algebraic elements. -/
theorem infinitesimalStandardPart_monotone (hK : HasQuadraticFactors K) :
    Monotone (infinitesimalStandardPart hK) := by
  let f := constantGerm K
  let st := infinitesimalStandardPart hK
  have hnonneg (x : boundedInfinitesimalSubring K) (hx : 0 ≤ x) : 0 ≤ st x := by
    by_contra h
    have hs : 0 < -(st x) := neg_pos.mpr (lt_of_not_ge h)
    have he := infinitesimalStandardPart_spec hK x (-(st x)) hs
    change |(x.val : InfinitesimalGerm K) - f (st x)| < f (-(st x)) at he
    rw [map_neg] at he
    have hx' : 0 ≤ (x.val : InfinitesimalGerm K) := hx
    have hm : -f (st x) ≤ (x.val : InfinitesimalGerm K) - f (st x) := by
      linarith
    exact (not_lt_of_ge (hm.trans (le_abs_self _))) he
  intro x y hxy
  have hyx := hnonneg (y - x) (sub_nonneg.mpr hxy)
  rw [map_sub] at hyx
  exact sub_nonneg.mp hyx

/-- The old field embeds into the bounded subring of the infinitesimal extension. -/
noncomputable def boundedInfinitesimalConstant (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : K →+* boundedInfinitesimalSubring K where
  toFun a := ⟨algebraMap (InfinitesimalRationalField K) (InfinitesimalField K)
    (algebraMap K (InfinitesimalRationalField K) a), by
      change BoundedOver (constantGerm K) (constantGerm K a)
      exact BoundedOver.map constantGerm_strictMono a⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' a b := by ext; simp
  map_mul' a b := by ext; simp

/-- A constant is its own standard part. -/
theorem infinitesimalStandardPart_constant (hK : HasQuadraticFactors K) (a : K) :
    infinitesimalStandardPart hK (boundedInfinitesimalConstant K a) = a := by
  change standardPartValue hK (boundedInfinitesimalConstant K a) = a
  apply standardPartValue_eq_of_infinitesimal hK (boundedInfinitesimalConstant K a) a
  intro r hr
  change |constantGerm K a - constantGerm K a| < constantGerm K r
  simpa only [sub_self, abs_zero, map_zero] using constantGerm_strictMono (K := K) hr

/-- The positive parameter itself is a bounded algebraic infinitesimal. -/
noncomputable def boundedInfinitesimalParameter (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : boundedInfinitesimalSubring K := by
  let e : InfinitesimalRationalField K :=
    ⟨positiveInfinitesimal K, IntermediateField.mem_adjoin_simple_self K _⟩
  refine ⟨algebraMap (InfinitesimalRationalField K) (InfinitesimalField K) e, 1, zero_lt_one, ?_⟩
  change |positiveInfinitesimal K| ≤ constantGerm K 1
  rw [abs_of_pos (positiveInfinitesimal_pos K)]
  exact (positiveInfinitesimal_lt_constantGerm K zero_lt_one).le

/-- Specializing a bounded relation replaces its infinitesimal parameter by zero. -/
theorem infinitesimalStandardPart_parameter (hK : HasQuadraticFactors K) :
    infinitesimalStandardPart hK (boundedInfinitesimalParameter K) = 0 := by
  change standardPartValue hK (boundedInfinitesimalParameter K) = 0
  apply standardPartValue_eq_of_infinitesimal hK (boundedInfinitesimalParameter K) 0
  intro r hr
  change |positiveInfinitesimal K - constantGerm K 0| < constantGerm K r
  rw [map_zero, sub_zero, abs_of_pos (positiveInfinitesimal_pos K)]
  exact positiveInfinitesimal_lt_constantGerm K hr

end RealClosed

end RealAlgebraicSets
