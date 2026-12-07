import SchubertSandwich.RealAlgebraicSets.Roadmaps.CurveSelectionTrace
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableSetOperations

/-! # Extending finite definable sets -/

namespace PolynomialSystems.PolynomiallyDefinableSet

open Set RealAlgebraicSets

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L] {n : ℕ}

/-- Definable existential membership is invariant under real closed
field extension. -/
theorem points_mapParameters_nonempty_iff
    (hK : HasQuadraticFactors K) (hL : HasQuadraticFactors L) (f : K →+* L) (hf : StrictMono f)
    (A : PolynomiallyDefinableSet K n) :
    (A.mapParameters f).points.Nonempty ↔ A.points.Nonempty := by
  have h := (A.formula.existsBlock n).holds_along_embedding hK hL f hf A.parameters
  change (∃ y : Fin n → L, A.formula.holds (prependVector (f ∘ A.parameters) n y)) ↔
    (∃ y : Fin n → K, A.formula.holds (prependVector A.parameters n y))
  simpa only [OrderedPolynomialFormula.holds_existsBlock] using h

/-- An inclusion between definable sets survives an ordered real closed
field extension. -/
theorem points_mapParameters_subset
    (hK : HasQuadraticFactors K) (hL : HasQuadraticFactors L) (f : K →+* L) (hf : StrictMono f)
    {A B : PolynomiallyDefinableSet K n} (h : A.points ⊆ B.points) :
    (A.mapParameters f).points ⊆ (B.mapParameters f).points := by
  intro x hx
  by_contra hxB
  have hnew : ((A.inter B.compl).mapParameters f).points.Nonempty := by
    refine ⟨x, ?_⟩
    rw [mapParameters_inter, mem_inter_iff]
    exact ⟨hx, hxB⟩
  obtain ⟨y, hy⟩ := (points_mapParameters_nonempty_iff hK hL f hf _).mp hnew
  exact ((mem_inter_iff _ _ y).mp hy).2 (h ((mem_inter_iff _ _ y).mp hy).1)

omit [LinearOrder K] [LinearOrder L] [IsStrictOrderedRing K] [IsRealClosed K]
  [IsStrictOrderedRing L] [IsRealClosed L] in
private theorem mapParameters_union (A B : PolynomiallyDefinableSet K n) (f : K →+* L) :
    (A.union B).mapParameters f = (A.mapParameters f).union (B.mapParameters f) := by
  change (((A.compl.inter B.compl).compl).mapParameters f) =
    (((A.mapParameters f).compl.inter (B.mapParameters f).compl).compl)
  have h := mapParameters_inter f A.compl B.compl
  exact congrArg compl h

omit [IsStrictOrderedRing K] [IsRealClosed K] [IsStrictOrderedRing L] [IsRealClosed L] in
private theorem exists_definable_finset_and_extension (f : K →+* L) (s : Finset (Fin n → K)) :
    ∃ A : PolynomiallyDefinableSet K n, A.points = (s : Set (Fin n → K)) ∧
      (A.mapParameters f).points = (f ∘ ·) '' (s : Set (Fin n → K)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let A : PolynomiallyDefinableSet K n := ⟨0, Fin.elim0, .quantifierFree (.truth false)⟩
    refine ⟨A, ?_, ?_⟩
    · rw [Finset.coe_empty]
      ext x
      change false = true ↔ x ∈ (∅ : Set (Fin n → K))
      simp
    · rw [Finset.coe_empty]
      ext x
      change false = true ↔ x ∈ (f ∘ ·) '' (∅ : Set (Fin n → K))
      simp
  | insert x s _ ih =>
    obtain ⟨A, hA, hAf⟩ := ih
    let X := pointDescription x
    have hX : X.points = {x} := Set.ext (mem_pointDescription x)
    have hXf : (X.mapParameters f).points = {f ∘ x} := Set.ext (mem_pointDescription (f ∘ x))
    refine ⟨X.union A, ?_, ?_⟩
    · rw [points_union, hX, hA, Finset.coe_insert, singleton_union]
    · rw [mapParameters_union, points_union, hXf, hAf, Finset.coe_insert, Set.image_insert_eq,
        singleton_union]

end PolynomialSystems.PolynomiallyDefinableSet
