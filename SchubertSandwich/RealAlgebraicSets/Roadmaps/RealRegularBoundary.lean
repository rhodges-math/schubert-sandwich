import SchubertSandwich.RealAlgebraicSets.Roadmaps.BoundaryComponentFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.ActiveConstraintField
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RealClosed

/-! # The component trace at a regular active boundary -/

namespace RealAlgebraicSets

open Set PolynomialSystems OrderedPolynomialFormula

variable {m n E I : ℕ}

/-- At a regular active point, the strict sublevel approaches the point
within its closed sublevel component. All sufficiently close strict
points also share one strict sublevel component. -/
theorem real_regularBoundary_conclusions
    {upper lower : OrderedPolynomialFormula (m + n)}
    (U : UniformDefinableConnectedCover.{0} upper) (L : UniformDefinableConnectedCover.{0} lower)
    {p : Fin E → (Fin n → ℝ) → ℝ} {q : Fin I → (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → ℝ} (hp : ∀ i, ContDiff ℝ 1 (p i)) (hq : ∀ j, ContDiff ℝ 1 (q j))
    (hG : ContDiff ℝ 1 G) (c : Fin m → ℝ) (x : Fin n → ℝ)
    (hxP : ∀ i, p i x = 0) (hxQ : ∀ j, 0 ≤ q j x) (hreg : RegularActiveLevel p q G x)
    (hupper : ∀ y, upper.holds (prependVector c n y) ↔
      (∀ i, p i y = 0) ∧ (∀ j, 0 ≤ q j y) ∧ G y ≤ G x)
    (hlower : ∀ y, lower.holds (prependVector c n y) ↔
      (∀ i, p i y = 0) ∧ (∀ j, 0 ≤ q j y) ∧ G y < G x) :
    (componentApproachFormula U lower).holds (prependVector c n x) ∧
      (componentNeighborhoodFormula L).holds (prependVector c n x) := by
  let : IsRealClosed ℝ := isRealClosed_real
  have hxUpper := (hupper x).mpr ⟨hxP, hxQ, le_rfl⟩
  obtain ⟨A, hxA, hA⟩ := U.exists_component hasQuadraticFactors_real c x hxUpper
  constructor
  · apply (holds_componentApproachFormula U lower c x).mpr
    intro r hr
    obtain ⟨y, hyG, γ, hγ⟩ := exists_regular_descending_sublevel_path hp hq hG hxP hxQ hreg
      (Metric.ball x r) Metric.isOpen_ball (Metric.mem_ball_self hr)
    let T := Set.range γ
    have hTsub : T ⊆ {z : Fin n → ℝ | upper.holds (prependVector c n z)} := by
      rintro z ⟨t, rfl⟩
      exact (hupper _).mpr (hγ t).2
    have hxT : x ∈ T := ⟨0, γ.source⟩
    have hyT : y ∈ T := ⟨1, γ.target⟩
    have hTA := hA.2.2 T hTsub (isDefinablyConnected_of_isConnected (isConnected_range
      γ.continuous))
      ⟨x, hxA, hxT⟩
    have hyW := hγ 1
    rw [γ.target] at hyW
    refine ⟨y, ⟨(hlower y).mpr ⟨hyW.2.1, hyW.2.2.1, hyG⟩,
      (U.holds_componentFormula hasQuadraticFactors_real c x y).mpr ⟨A, hxA, hTA hyT, hA⟩⟩, ?_⟩
    simpa only [Metric.mem_ball, dist_pi_lt_iff hr, Real.dist_eq] using hyW.1
  · obtain ⟨W, hW, hxW, hWpath⟩ := exists_pathConnected_strictSublevel hp hq hG hxP hxQ hreg
    obtain ⟨r, hr, hnear⟩ := exists_box_subset_of_isOpen hW hxW
    let T := {y ∈ W | (∀ i, p i y = 0) ∧ (∀ j, 0 ≤ q j y) ∧ G y < G x}
    obtain ⟨y, hy⟩ := hWpath.isConnected.1
    have hylower := (hlower y).mpr hy.2
    obtain ⟨B, hyB, hB⟩ := L.exists_component hasQuadraticFactors_real c y hylower
    have hTsub : T ⊆ {z : Fin n → ℝ | lower.holds (prependVector c n z)} :=
      fun z hz => (hlower z).mpr hz.2
    have hTB := hB.2.2 T hTsub (isDefinablyConnected_of_isConnected hWpath.isConnected)
      ⟨y, hyB, hy⟩
    apply (holds_componentNeighborhoodFormula L c x).mpr
    refine ⟨y, hylower, r, hr, fun z hz hzx => ?_⟩
    exact (L.holds_componentFormula hasQuadraticFactors_real c y z).mpr
      ⟨B, hyB, hTB ⟨hnear z hzx, (hlower z).mp hz⟩, hB⟩

end RealAlgebraicSets
