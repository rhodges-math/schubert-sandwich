import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableRegularClipping
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RegularBandRetraction
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RealClosed

/-! # The slice of a compact regular band as a definable component -/

namespace RealAlgebraicSets

open Set PolynomialSystems

variable {m n E I : ℕ}

/-- A compact regular band induces a component correspondence with
each of its levels. -/
theorem real_closedBand_componentCompatibility
    {upper lower : OrderedPolynomialFormula (m + n)}
    (U : UniformDefinableConnectedCover.{0} upper) (L : UniformDefinableConnectedCover.{0} lower)
    (c : Fin m → ℝ) {p : Fin E → (Fin n → ℝ) → ℝ} {q : Fin I → (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → ℝ} {a b h : ℝ} (hh : h ∈ Icc a b)
    (hp : ∀ i, ContDiff ℝ 2 (p i)) (hq : ∀ j, ContDiff ℝ 2 (q j)) (hG : ContDiff ℝ 2 G)
    (hS : IsCompact (basicClosedSet p q))
    (hreg : ∀ x ∈ basicClosedSet p q ∩ G ⁻¹' Icc a b, RegularActiveLevel p q G x)
    (hUpper : {x : Fin n → ℝ | upper.holds (prependVector c n x)} =
      basicClosedSet p q ∩ G ⁻¹' Icc a b)
    (hLower : {x : Fin n → ℝ | lower.holds (prependVector c n x)} =
      basicClosedSet p q ∩ G ⁻¹' {h}) :
    (componentCompatibilityFormula U L).holds c := by
  let : IsRealClosed ℝ := isRealClosed_real
  let A := basicClosedSet p q ∩ G ⁻¹' Icc a b
  let B := basicClosedSet p q ∩ G ⁻¹' {h}
  have hBsub : B ⊆ A := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change G x ∈ Icc a b
    rw [show G x = h from hx.2]
    exact hh
  have hA : IsCompact A := hS.inter_right (isClosed_Icc.preimage hG.continuous)
  apply componentCompatibility_of_regular_clip hasQuadraticFactors_real U L c
  intro C hC
  rw [hUpper] at hC
  change IsDefinableComponent {x : Fin n → ℝ | lower.holds (prependVector c n x)}
    (C ∩ {x : Fin n → ℝ | lower.holds (prependVector c n x)})
  rw [hLower]
  obtain ⟨x, hx⟩ := hC.2.1.1
  have he := definableComponent_eq_connected hA hC hx
  have hconn := regularBand_component_fiber_isConnected hp hq hG hh hA hreg (hC.1 hx)
  have honly : C ∩ B = C ∩ G ⁻¹' {h} := by
    ext y
    exact ⟨fun hy => ⟨hy.1, hy.2.2⟩, fun hy => ⟨hy.1, (hC.1 hy.1).1, hy.2⟩⟩
  have hconn' : IsDefinablyConnected (C ∩ B) :=
    isDefinablyConnected_of_isConnected (honly.symm ▸ (he.symm ▸ hconn))
  refine ⟨inter_subset_right, hconn', fun D hD hDc hCD => ?_⟩
  obtain ⟨z, hzC, hzD⟩ := hCD
  have hDC := hC.2.2 D (hD.trans hBsub) hDc ⟨z, hzC.1, hzD⟩
  exact fun y hy => ⟨hDC hy, hD hy⟩

end RealAlgebraicSets
