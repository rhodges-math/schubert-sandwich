import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmFormulaBlocks
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmUnivariateSets

/-! # Polynomially definable sets with field parameters -/
namespace PolynomialSystems

open MvPolynomial Set

/-- Integer polynomial evaluation respects subtraction. -/
theorem eval₂_subtraction {K : Type*} [Field K] {n : ℕ} (x : Fin n → K)
    (p q : MvPolynomial (Fin n) ℤ) :
    eval₂ (Int.castRingHom K) x (p - q) =
      eval₂ (Int.castRingHom K) x p - eval₂ (Int.castRingHom K) x q :=
  (eval₂Hom (Int.castRingHom K) x).map_sub _ _

/-- A polynomial formula with a fixed tuple of coefficient parameters. -/
structure PolynomiallyDefinableSet (K : Type*) (n : ℕ) where
  /-- Number of fixed parameters. -/
  parameterCount : ℕ
  /-- The fixed parameter values. -/
  parameters : Fin parameterCount → K
  /-- Formula evaluated on the point followed by the parameters. -/
  formula : OrderedPolynomialFormula (parameterCount + n)

namespace PolynomiallyDefinableSet

variable {K L : Type*} [Field K] [LinearOrder K] [Field L] [LinearOrder L]

/-- Interpret the formula as a set of coordinate vectors. -/
def points {n : ℕ} (S : PolynomiallyDefinableSet K n) : Set (Fin n → K) :=
  {x | S.formula.holds (prependVector S.parameters n x)}

/-- Transport the fixed parameters along a field homomorphism. -/
def mapParameters {n : ℕ} (S : PolynomiallyDefinableSet K n) (f : K →+* L) :
    PolynomiallyDefinableSet L n :=
  ⟨S.parameterCount, f ∘ S.parameters, S.formula⟩

/-- Extension along an ordered field embedding preserves and reflects membership. -/
theorem mem_mapParameters_iff [IsStrictOrderedRing K] [IsRealClosed K]
    [IsStrictOrderedRing L] [IsRealClosed L]
    (hK : RealAlgebraicSets.HasQuadraticFactors K) (hL : RealAlgebraicSets.HasQuadraticFactors L)
    (f : K →+* L) (hf : StrictMono f) {n : ℕ} (S : PolynomiallyDefinableSet K n) (x : Fin n → K) :
    (f ∘ x) ∈ (S.mapParameters f).points ↔ x ∈ S.points := by
  change S.formula.holds (prependVector (f ∘ S.parameters) n (f ∘ x)) ↔ _
  rw [prependVector_comp]
  exact S.formula.holds_along_embedding hK hL f hf _

/-- The set of scalars described by a unary formula. -/
def scalars (S : PolynomiallyDefinableSet K 1) : Set K :=
  {t | S.formula.holds (Fin.cons t S.parameters)}

/-- Membership of an old scalar is preserved and reflected by an ordered embedding. -/
theorem mem_mapParameters_scalars_iff [IsStrictOrderedRing K] [IsRealClosed K]
    [IsStrictOrderedRing L] [IsRealClosed L]
    (hK : RealAlgebraicSets.HasQuadraticFactors K) (hL : RealAlgebraicSets.HasQuadraticFactors L)
    (f : K →+* L) (hf : StrictMono f) (S : PolynomiallyDefinableSet K 1) (t : K) :
    f t ∈ (S.mapParameters f).scalars ↔ t ∈ S.scalars := by
  change S.formula.holds (Fin.cons (f t) (f ∘ S.parameters)) ↔ _
  have he : (Fin.cons (f t) (f ∘ S.parameters) : Fin (S.parameterCount + 1) → L) =
      f ∘ Fin.cons t S.parameters := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [he]
  exact S.formula.holds_along_embedding hK hL f hf _

variable [IsStrictOrderedRing K] [IsRealClosed K]

/-- A definable set on the line has a presentation by finitely many
univariate polynomial sign tests over the field. -/
theorem exists_sign_presentation_scalars (hK : RealAlgebraicSets.HasQuadraticFactors K)
    (S : PolynomiallyDefinableSet K 1) :
    ∃ m : ℕ, ∃ p : Fin m → Polynomial K, ∃ tests : Fin m → SignTest, ∃ body : SignFormula m,
      ∀ t, t ∈ S.scalars ↔ body.holds (fun i => signTestInField (tests i) ((p i).eval t)) := by
  let f := S.formula.eliminate
  let P := f.present
  let p (i : Fin P.atoms) : Polynomial K :=
    Polynomial.map (eval₂Hom (Int.castRingHom K) S.parameters)
      (finSuccEquiv ℤ S.parameterCount (P.polynomial i))
  refine ⟨P.atoms, p, P.test, P.body, fun t => ?_⟩
  have he (i : Fin P.atoms) : (p i).eval t = MvPolynomial.eval₂ (Int.castRingHom K)
      (Fin.cons t S.parameters) (P.polynomial i) := by
    exact CoefficientProgram.eval_splitFirst (P.polynomial i) S.parameters t
  change S.formula.holds (Fin.cons t S.parameters) ↔ _
  rw [← S.formula.holds_eliminate hK, ← f.present_holds]
  simp only [FiniteSignPresentation.holds, he]
  rfl

/-- Every definable set on the line is either full or empty immediately to
the right of zero. -/
theorem scalars_const_near_zero (hK : RealAlgebraicSets.HasQuadraticFactors K)
    (S : PolynomiallyDefinableSet K 1) :
    ∃ ε > 0, ∀ t ∈ Ioo 0 ε, ∀ u ∈ Ioo 0 ε, (t ∈ S.scalars ↔ u ∈ S.scalars) := by
  obtain ⟨m, p, tests, body, hS⟩ := exists_sign_presentation_scalars hK S
  obtain ⟨ε, hε, h⟩ := signFormula_holds_const_near_zero hK p tests body
  exact ⟨ε, hε, fun t ht u hu => (hS t).trans ((h t ht u hu).trans (hS u).symm)⟩

/-- Definable nonempty bounded-below sets of scalars have infima. -/
theorem scalars_exists_isGLB (hK : RealAlgebraicSets.HasQuadraticFactors K)
    (S : PolynomiallyDefinableSet K 1) (hne : S.scalars.Nonempty) (hb : BddBelow S.scalars) :
    ∃ l, IsGLB S.scalars l := by
  obtain ⟨m, p, tests, body, hS⟩ := exists_sign_presentation_scalars hK S
  exact exists_isGLB_of_signFormula hK p tests body S.scalars hS hne hb

end PolynomiallyDefinableSet

end PolynomialSystems
