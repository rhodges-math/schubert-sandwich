import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableRadii
import SchubertSandwich.RealAlgebraicSets.Roadmaps.StandardPartEvaluation
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RelativeQuadraticFactors

/-! # Standard parts of polynomially definable sets -/
namespace RealAlgebraicSets

open PolynomialSystems Set

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L]

omit [IsRealClosed K] in
/-- Definable sets have an infinitesimally close point whenever they meet
every box of old positive radius. -/
theorem mem_standardPartImage_iff_neighborhood
    (hL : HasQuadraticFactors L) (f : K →+* L) (hf : StrictMono f)
    {η : L} (hη : 0 < η) (hηsmall : InfinitesimalOver f η)
    {n : ℕ} (S : PolynomiallyDefinableSet L n) (x : Fin n → K) :
    x ∈ standardPartImage f S.points ↔
      ∀ ε : K, 0 < ε → f ε ∈ (S.radiusQuery (f ∘ x)).scalars := by
  have he : (S.radiusQuery (f ∘ x)).scalars = radiiMeeting f S.points x :=
    Set.ext fun r => S.mem_radiusQuery_iff (f ∘ x) r
  rw [he]
  apply mem_standardPartImage_iff_old_radii f hf hη hηsmall
  rw [← he]
  exact S.radiusQuery_exists_isGLB hL (f ∘ x)

/-- The old coordinate boxes describe closure in the finite product of the ordered field. -/
def boxClosure {n : ℕ} (A : Set (Fin n → K)) : Set (Fin n → K) :=
  {x | ∀ ε : K, 0 < ε → ∃ y ∈ A, ∀ i, |y i - x i| < ε}

/-- The standard parts of the extension of an old definable set are exactly
its old-field closure. -/
theorem standardPartImage_eq_boxClosure
    (hK : HasQuadraticFactors K) (hL : HasQuadraticFactors L) (f : K →+* L) (hf : StrictMono f)
    {η : L} (hη : 0 < η) (hηsmall : InfinitesimalOver f η)
    {n : ℕ} (S : PolynomiallyDefinableSet K n) :
    standardPartImage f (S.mapParameters f).points = boxClosure S.points := by
  ext x
  rw [mem_standardPartImage_iff_neighborhood hL f hf hη hηsmall]
  rw [← PolynomiallyDefinableSet.mapParameters_radiusQuery]
  constructor
  · intro h ε hε
    have hq := ((S.radiusQuery x).mem_mapParameters_scalars_iff hK hL f hf ε).mp (h ε hε)
    exact ((S.mem_radiusQuery_iff x ε).mp hq).2
  · intro h ε hε
    have hq : ε ∈ (S.radiusQuery x).scalars := (S.mem_radiusQuery_iff x ε).mpr ⟨hε, h ε hε⟩
    exact ((S.radiusQuery x).mem_mapParameters_scalars_iff hK hL f hf ε).mpr hq

section InfinitesimalField

variable (K)

/-- View an old constant in the ordered one-parameter algebraic extension. -/
noncomputable def infinitesimalFieldConstant : K →+* InfinitesimalField K :=
  (boundedInfinitesimalSubring K).subtype.comp (boundedInfinitesimalConstant K)

omit [IsRealClosed K] in
/-- The ordered algebraic extension preserves the order on the old constants. -/
theorem infinitesimalFieldConstant_strictMono : StrictMono (infinitesimalFieldConstant K) := by
  intro a b hab
  change constantGerm K a < constantGerm K b
  exact Filter.Germ.coe_lt.mpr (.of_forall fun _ => hab)

omit [IsRealClosed K] in
/-- The distinguished parameter is positive in the ordered algebraic extension. -/
theorem boundedInfinitesimalParameter_pos :
    (0 : InfinitesimalField K) < (boundedInfinitesimalParameter K).val := by
  change (0 : InfinitesimalGerm K) < positiveInfinitesimal K
  exact positiveInfinitesimal_pos K

omit [IsRealClosed K] in
/-- The parameter is smaller than every old positive constant. -/
theorem boundedParameter_infinitesimalOver :
    InfinitesimalOver (infinitesimalFieldConstant K) (boundedInfinitesimalParameter K).val := by
  intro r hr
  change |positiveInfinitesimal K| < constantGerm K r
  rw [abs_of_pos (positiveInfinitesimal_pos K)]
  exact positiveInfinitesimal_lt_constantGerm K hr

variable {K}

/-- Every vector bounded over the old ordered field has a standard part. -/
theorem exists_standardPart_of_bounded_vector (hK : HasQuadraticFactors K)
    {n : ℕ} (z : Fin n → InfinitesimalField K)
    (hz : ∀ i, BoundedOver (infinitesimalFieldConstant K) (z i)) :
    ∃ x : Fin n → K, ∀ i, InfinitesimalOver (infinitesimalFieldConstant K)
      (z i - infinitesimalFieldConstant K (x i)) := by
  have h (i : Fin n) : ∃ r : K, InfinitesimalOver (infinitesimalFieldConstant K)
      (z i - infinitesimalFieldConstant K r) := by
    have hb : BoundedOver (constantGerm K) ((z i : InfinitesimalField K) : InfinitesimalGerm K) :=
      hz i
    obtain ⟨r, hr, _⟩ := existsUnique_infinitesimal_standardPart hK hb
    exact ⟨r, hr⟩
  exact Classical.axiomOfChoice h

end InfinitesimalField

end RealAlgebraicSets
