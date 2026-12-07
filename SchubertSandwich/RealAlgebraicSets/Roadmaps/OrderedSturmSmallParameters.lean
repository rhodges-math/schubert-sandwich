import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableSets
import SchubertSandwich.RealAlgebraicSets.Roadmaps.InfinitesimalBounds

/-! # Specializing a definable family at a positive infinitesimal -/
namespace PolynomialSystems.PolynomiallyDefinableSet

open MvPolynomial Set

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L]

private noncomputable def intervalBody (m : ℕ) : OrderedPolynomialFormula (m + 1 + 1) :=
  .quantifierFree (.conj (.test .gt (X 0)) (.test .gt (X (0 : Fin (m + 1)).succ - X 0)))

private def intervalIndex (m : ℕ) : Fin (m + 1) → Fin (m + 1 + 1) :=
  Fin.cons 0 (Fin.succ ∘ Fin.succ)

private theorem intervalBody_holds {m : ℕ} (p : Fin m → K) (δ t : K) :
    (intervalBody m).holds (Fin.cons t (Fin.cons δ p)) ↔ t ∈ Ioo 0 δ := by
  change (0 < eval₂ (Int.castRingHom K) (Fin.cons t (Fin.cons δ p)) (X 0) ∧
      0 < eval₂ (Int.castRingHom K) (Fin.cons t (Fin.cons δ p)) (X (0 : Fin (m + 1)).succ - X 0)) ↔
        _
  simp only [eval₂_subtraction, eval₂_X, Fin.cons_zero, Fin.cons_succ, sub_pos, mem_Ioo]

private theorem intervalIndex_comp {A : Type*} {m : ℕ} (p : Fin m → A) (δ t : A) :
    Fin.cons t (Fin.cons δ p) ∘ intervalIndex m = Fin.cons t p := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [intervalIndex]

private noncomputable def allBelow (S : PolynomiallyDefinableSet K 1) :
    OrderedPolynomialFormula (S.parameterCount + 1) :=
  .forall' (.disj (.neg (intervalBody S.parameterCount)) (S.formula.rename
    (intervalIndex S.parameterCount)))

private theorem allBelow_holds (S : PolynomiallyDefinableSet K 1) (δ : K) :
    S.allBelow.holds (Fin.cons δ S.parameters) ↔ ∀ t ∈ Ioo 0 δ, t ∈ S.scalars := by
  change (∀ t : K, ¬(intervalBody S.parameterCount).holds (Fin.cons t (Fin.cons δ S.parameters)) ∨
    (S.formula.rename (intervalIndex S.parameterCount)).holds (Fin.cons t
      (Fin.cons δ S.parameters))) ↔ _
  apply forall_congr'
  intro t
  rw [intervalBody_holds, OrderedPolynomialFormula.rename_holds, intervalIndex_comp]
  by_cases h : t ∈ Ioo 0 δ <;> simp [h, scalars]

/-- The formula asserting that the interval from zero to its first
free variable contains a member of the set. -/
noncomputable def someBelow (S : PolynomiallyDefinableSet K 1) :
    OrderedPolynomialFormula (S.parameterCount + 1) :=
  .exists' (.conj (intervalBody S.parameterCount) (S.formula.rename
    (intervalIndex S.parameterCount)))

/-- The formula expresses existence of a set member in the open interval. -/
theorem someBelow_holds (S : PolynomiallyDefinableSet K 1) (δ : K) :
    S.someBelow.holds (Fin.cons δ S.parameters) ↔ ∃ t ∈ Ioo 0 δ, t ∈ S.scalars := by
  change (∃ t : K, (intervalBody S.parameterCount).holds (Fin.cons t (Fin.cons δ S.parameters)) ∧
    (S.formula.rename (intervalIndex S.parameterCount)).holds (Fin.cons t
      (Fin.cons δ S.parameters))) ↔ _
  simp only [intervalBody_holds, OrderedPolynomialFormula.rename_holds, intervalIndex_comp]
  rfl

omit [IsStrictOrderedRing K] [LinearOrder K] [LinearOrder L] in
private theorem map_cons_constant {m : ℕ} (f : K →+* L) (δ : K) (p : Fin m → K) :
    (Fin.cons (f δ) (f ∘ p) : Fin (m + 1) → L) = f ∘ Fin.cons δ p := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- A unary definable set contains the positive infinitesimal exactly
when it has old positive members arbitrarily close to zero. -/
theorem mem_parameterScalars_iff_small [IsRealClosed K]
    [IsStrictOrderedRing L] [IsRealClosed L]
    (hK : RealAlgebraicSets.HasQuadraticFactors K) (hL : RealAlgebraicSets.HasQuadraticFactors L)
    (f : K →+* L) (hf : StrictMono f) {η : L} (hη : 0 < η)
    (hηsmall : RealAlgebraicSets.InfinitesimalOver f η) (S : PolynomiallyDefinableSet K 1) :
    η ∈ (S.mapParameters f).scalars ↔
      ∀ δ : K, 0 < δ → ∃ t ∈ Ioo 0 δ, t ∈ S.scalars := by
  have hsmall (δ : K) (hδ : 0 < δ) : η ∈ Ioo 0 (f δ) :=
    ⟨hη, (le_abs_self η).trans_lt (hηsmall δ hδ)⟩
  have hsome (δ : K) :
      (S.mapParameters f).someBelow.holds (Fin.cons (f δ) (f ∘ S.parameters)) ↔
        S.someBelow.holds (Fin.cons δ S.parameters) := by
    change S.someBelow.holds (Fin.cons (f δ) (f ∘ S.parameters)) ↔ _
    rw [map_cons_constant]
    exact S.someBelow.holds_along_embedding hK hL f hf _
  have hall (δ : K) :
      (S.mapParameters f).allBelow.holds (Fin.cons (f δ) (f ∘ S.parameters)) ↔
        S.allBelow.holds (Fin.cons δ S.parameters) := by
    change S.allBelow.holds (Fin.cons (f δ) (f ∘ S.parameters)) ↔ _
    rw [map_cons_constant]
    exact S.allBelow.holds_along_embedding hK hL f hf _
  constructor
  · intro h δ hδ
    apply (someBelow_holds S δ).mp
    exact (hsome δ).mp ((someBelow_holds (S.mapParameters f) (f δ)).mpr ⟨η, hsmall δ hδ, h⟩)
  · intro h
    obtain ⟨δ, hδ, hconst⟩ := S.scalars_const_near_zero hK
    obtain ⟨t, ht, htmem⟩ := h δ hδ
    have hre := (allBelow_holds S δ).mpr (fun u hu => (hconst t ht u hu).mp htmem)
    exact (allBelow_holds (S.mapParameters f) (f δ)).mp ((hall δ).mpr hre) η (hsmall δ hδ)

end PolynomialSystems.PolynomiallyDefinableSet
