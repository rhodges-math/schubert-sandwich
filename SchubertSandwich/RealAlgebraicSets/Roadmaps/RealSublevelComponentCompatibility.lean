import SchubertSandwich.RealAlgebraicSets.Roadmaps.SublevelComponentFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RealClosed

/-! # The regular band lemma in first-order component form -/

namespace RealAlgebraicSets

open Set PolynomialSystems

variable {m n : ℕ}

private theorem holds_componentFormula_iff_realComponent
    {F : OrderedPolynomialFormula (m + n)} (C : UniformDefinableConnectedCover.{0} F)
    (c : Fin m → ℝ) {A : Set (Fin n → ℝ)} (hA : IsCompact A)
    (he : A = {z : Fin n → ℝ | F.holds (prependVector c n z)})
    (x y : Fin n → ℝ) :
    C.componentFormula.holds (prependVector (prependVector c n x) n y) ↔
      y ∈ connectedComponentIn A x := by
  let : IsRealClosed ℝ := isRealClosed_real
  rw [C.holds_componentFormula hasQuadraticFactors_real, ← he]
  constructor
  · rintro ⟨P, hx, hy, hp⟩
    exact definableComponent_eq_connected hA hp hx ▸ hy
  · intro hy
    have hxA := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
    have hx' : F.holds (prependVector c n x) := by
      change x ∈ {z : Fin n → ℝ | F.holds (prependVector c n z)}
      rwa [← he]
    obtain ⟨P, hx, hp⟩ := C.exists_component hasQuadraticFactors_real c x hx'
    have hp' : IsDefinableComponent A P.points := he.symm ▸ hp
    exact ⟨P, hx, (definableComponent_eq_connected hA hp' hx).symm ▸ hy, hp'⟩

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The real regular-band lemma yields the first-order assertion that
each upper component clips to a lower component. -/
theorem holds_compatibility_of_regular_band
    {upper lower : OrderedPolynomialFormula (m + n)}
    (U : UniformDefinableConnectedCover.{0} upper) (L : UniformDefinableConnectedCover.{0} lower)
    (c : Fin m → ℝ) {p : I → (Fin n → ℝ) → ℝ} {q : J → (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ}
    {a b : ℝ} (hab : a < b) (hS : IsCompact (basicClosedSet p q))
    (hp : ∀ i, ContDiff ℝ 2 (p i)) (hq : ∀ j, ContDiff ℝ 2 (q j)) (hG : ContDiff ℝ 2 G)
    (hreg : ∀ x ∈ basicClosedSet p q ∩ G ⁻¹' Ioc a b, RegularActiveLevel p q G x)
    (hU : basicClosedSet p q ∩ G ⁻¹' Iic b = {x : Fin n → ℝ | upper.holds (prependVector c n x)})
    (hL : basicClosedSet p q ∩ G ⁻¹' Iic a = {x : Fin n → ℝ | lower.holds (prependVector c n x)}) :
    (componentCompatibilityFormula U L).holds c := by
  let : IsRealClosed ℝ := isRealClosed_real
  let S := basicClosedSet p q
  let A := S ∩ G ⁻¹' Iic b
  let B := S ∩ G ⁻¹' Iic a
  have hA : IsCompact A := hS.inter_right (isClosed_Iic.preimage hG.continuous)
  have hB : IsCompact B := hS.inter_right (isClosed_Iic.preimage hG.continuous)
  have hBA : B ⊆ A := fun x hx => ⟨hx.1, hx.2.trans hab.le⟩
  have hUpper (x y : Fin n → ℝ) :
      U.componentFormula.holds (prependVector (prependVector c n x) n y) ↔ y ∈
        connectedComponentIn A x :=
    holds_componentFormula_iff_realComponent U c hA hU x y
  have hLower (x y : Fin n → ℝ) :
      L.componentFormula.holds (prependVector (prependVector c n x) n y) ↔ y ∈
        connectedComponentIn B x :=
    holds_componentFormula_iff_realComponent L c hB hL x y
  apply (holds_componentCompatibilityFormula U L c).mpr
  intro x hx
  have hxA : x ∈ A := by
    change x ∈ basicClosedSet p q ∩ G ⁻¹' Iic b
    rw [hU]
    exact hx
  let C := connectedComponentIn A x
  let D := C ∩ G ⁻¹' Iic a
  have hD : IsConnected D := component_sublevel_of_no_critical_values hp hq hG hab hS hreg hxA
  obtain ⟨y, hy⟩ := hD.1
  have hDB : D ⊆ B := fun z hz => ⟨(connectedComponentIn_subset _ _ hz.1).1, hz.2⟩
  have hDy : D = connectedComponentIn B y := by
    apply subset_antisymm (hD.2.subset_connectedComponentIn hy hDB)
    intro z hz
    have hmap : connectedComponentIn B y ⊆ A := (connectedComponentIn_subset _ _).trans hBA
    have hzC := isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hDB hy)) hmap hz
    rw [← connectedComponentIn_eq hy.1] at hzC
    exact ⟨hzC, (connectedComponentIn_subset _ _ hz).2⟩
  have hyL : lower.holds (prependVector c n y) := by
    change y ∈ {x : Fin n → ℝ | lower.holds (prependVector c n x)}
    rw [← hL]
    exact hDB hy
  refine ⟨y, hyL, (hUpper x y).mpr hy.1, fun z => ?_⟩
  rw [hLower, hUpper, ← hDy]
  change z ∈ D ↔ z ∈ {x : Fin n → ℝ | lower.holds (prependVector c n x)} ∧ z ∈ C
  rw [← hL]
  exact ⟨fun h => ⟨hDB h, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

end RealAlgebraicSets
