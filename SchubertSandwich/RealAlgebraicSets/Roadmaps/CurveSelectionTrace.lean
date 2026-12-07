import SchubertSandwich.RealAlgebraicSets.Roadmaps.CurveSelectionNear
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinablyConnectedMaps

/-! # Definable curve selection with its endpoint -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems PolynomiallyDefinableSet
open scoped Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n : ℕ}

omit [IsStrictOrderedRing K] [IsRealClosed K] in
/-- The singleton with the given coordinates. -/
noncomputable def pointDescription {d : ℕ} (x : Fin d → K) : PolynomiallyDefinableSet K d :=
  ⟨d, x, .allFin d fun i => .coordinateEq (prependedIndex d d i) (originalIndex d d i)⟩

omit [IsStrictOrderedRing K] [IsRealClosed K] in
/-- The singleton description holds at its designated point. -/
theorem mem_pointDescription {d : ℕ} (x y : Fin d → K) :
    y ∈ (pointDescription x).points ↔ y = x := by
  change (OrderedPolynomialFormula.allFin d fun i =>
    .coordinateEq (prependedIndex d d i) (originalIndex d d i)).holds (prependVector x d y) ↔ _
  simp only [OrderedPolynomialFormula.holds_allFin, OrderedPolynomialFormula.holds_coordinateEq,
    prependVector_prependedIndex, prependVector_originalIndex]
  exact ⟨funext, fun h i => congrFun h i⟩

omit [IsStrictOrderedRing K] [IsRealClosed K] in
private noncomputable def zeroParameter (n : ℕ) : PolynomiallyDefinableSet K (n + 1) :=
  (pointDescription (fun _ : Fin 1 => (0 : K))).pullCoordinates (fun _ => 0)

omit [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem mem_zeroParameter (t : K) (y : Fin n → K) :
    Fin.cons t y ∈ (zeroParameter (K := K) n).points ↔ t = 0 := by
  rw [zeroParameter, mem_pullCoordinates_iff, mem_pointDescription]
  exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩

omit [IsRealClosed K] in
private theorem continuousAt_boxBounds [TopologicalSpace K] [OrderTopology K]
    {f : K → Fin n → K} {t : K} (hf : ContinuousAt f t) {ε : K} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : K, |u - t| < δ → ∀ i, |f u i - f t i| < ε := by
  let U : Set (Fin n → K) := Set.univ.pi fun i => Ioo (f t i - ε) (f t i + ε)
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have ht : f t ∈ U := fun i _ => ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
  obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hf.preimage_mem_nhds (hU.mem_nhds ht))
  refine ⟨min (t - a) (b - t), lt_min (sub_pos.mpr ha) (sub_pos.mpr hb), fun u hu i => ?_⟩
  have hm := abs_lt.mp hu
  have hu' : u ∈ Ioo a b := ⟨by linarith [min_le_left (t - a) (b - t)],
    by linarith [min_le_right (t - a) (b - t)]⟩
  have h := hs hu' i (mem_univ i)
  exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

omit [IsRealClosed K] in
private theorem boxContinuousOn_completedApproach [TopologicalSpace K] [OrderTopology K]
    {γ : K → Fin n → K} {x : Fin n → K} {ε e : K} (he : e < ε)
    (hγ : ContinuousOn γ (Ioo 0 ε)) (hnear : ∀ t ∈ Ioo 0 ε, ∀ i, |γ t i - x i| < t) :
    BoxContinuousOn (fun v : Fin 1 → K => if v 0 = 0 then x else γ (v 0))
      {v : Fin 1 → K | v 0 ∈ Icc 0 e} := by
  classical
  intro v hv η hη
  by_cases hzero : v 0 = 0
  · refine ⟨η, hη, fun u hu hn i => ?_⟩
    change u 0 ∈ Icc 0 e at hu
    by_cases hu₀ : u 0 = 0
    · simp [hzero, hu₀, hη]
    · have hu' : u 0 ∈ Ioo 0 ε := ⟨lt_of_le_of_ne hu.1 (Ne.symm hu₀), hu.2.trans_lt he⟩
      have hlt : u 0 < η := by simpa only [hzero, sub_zero, abs_of_nonneg hu.1] using hn 0
      simp only [hzero, ite_true, hu₀, ite_false]
      exact (hnear _ hu' i).trans hlt
  · change v 0 ∈ Icc 0 e at hv
    have hv₀ : 0 < v 0 := lt_of_le_of_ne hv.1 (Ne.symm hzero)
    have hv' : v 0 ∈ Ioo 0 ε := ⟨hv₀, hv.2.trans_lt he⟩
    have hc := (hγ _ hv').continuousAt (isOpen_Ioo.mem_nhds hv')
    obtain ⟨δ, hδ, hD⟩ := continuousAt_boxBounds hc hη
    refine ⟨min δ (v 0), lt_min hδ hv₀, fun u _ hn i => ?_⟩
    have hlt := hn 0
    have hu₀ : u 0 ≠ 0 := by
      intro hu
      rw [hu, zero_sub, abs_neg, abs_of_pos hv₀] at hlt
      exact hlt.not_ge (min_le_right _ _)
    simp only [hzero, ite_false, hu₀]
    exact hD (u 0) (hlt.trans_le (min_le_left _ _)) i

end RealAlgebraicSets
