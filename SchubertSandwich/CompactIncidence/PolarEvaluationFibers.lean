import SchubertSandwich.CompactIncidence.EvaluationCoordinates
import SchubertSandwich.CompactIncidence.UnitaryIntersectionCount
import SchubertSandwich.CompactIncidence.UnitaryRegularity

/-! # Finite regular fibers of the Schubert evaluation map

A fiber avoiding the radial boundary is identified with the corresponding
incidence-target fiber by the polar parametrization. The unitary generic
count and Sard's theorem then give the cardinality and regularity.
-/

noncomputable section

namespace CompactIncidence

open Schubert.FinPermutation SchubertIntersections Set MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.Frobenius

/-- The ordinary fiber of the circle-valued source evaluation at a unitary target. -/
def evSchubFiber {n : ℕ} (u v w : Equiv.Perm (Fin n)) (G : UnitaryPair n) :
    Set (PolarParameterSpace (schubertWords u v w)) :=
  {ω | evSchub u v w ω = G}

/-- Interior Schubert evaluation fibers are precisely the corresponding flag intersections. -/
def evSchubFiberEquiv {n : ℕ} (u v w : Equiv.Perm (Fin n)) (G : UnitaryPair n)
    (hinterior : evSchubFiber u v w G ⊆ polarParameterInterior (schubertWords u v w)) :
    evSchubFiber u v w G ≃ unitarySchubertIntersection u v w G := by
  let e := incidenceTargetFiberEquiv u v w G
  let f : evSchubFiber u v w G → {p : SchubertIncidenceSpace u v w // incidenceTarget p = G} :=
    fun ω => ⟨incidencePar u v w ω.val, ω.prop⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).trans e
  · intro a b h
    exact Subtype.ext (incidencePar_injOn_interior u v w
      (hinterior a.prop) (hinterior b.prop) (congrArg Subtype.val h))
  · intro p
    obtain ⟨ω, hω⟩ := incidencePar_surjective u v w p.val
    have hG : evSchub u v w ω = G :=
      (congrArg (incidenceTarget (u := u) (v := v) (w := w)) hω).trans p.prop
    exact ⟨⟨ω, hG⟩, Subtype.ext hω⟩

/-- The lifted radial coordinate coincides with the interval coordinate. -/
theorem schubertPolarLift_radial {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v)
    (ω : PolarParameterSpace (schubertWords u v w)) (i : Fin (schubertWords u v w).size) :
    schubertPolarLift u v w hb ω
        (finCongr (schubertWords_dimension u v w hb)
          (sourceIndexEquiv (schubertWords u v w) (.inl i))) =
      ω.1 i := by
  have h := congrFun ((schubertSourceReindex u v w hb).apply_symm_apply
    (normalizedPolarLift (schubertWords u v w) ω)) (sourceIndexEquiv (schubertWords u v w) (.inl i))
  rw [schubertSourceReindex_apply, normalizedPolarLift_radius] at h
  exact h

/-- The evaluation image of the radial boundary is Haar-null. -/
theorem measure_evSchub_boundary {n : ℕ} (hn : 0 < n)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (μ : Measure (UnitaryPair n)) [SFinite μ] [IsMulLeftInvariant μ] :
    μ (evSchub u v w '' (polarParameterInterior (schubertWords u v w))ᶜ) = 0 := by
  apply measure_mono_null ?_ (measure_schubertUnitaryBoundaryValues hn u v w hb μ)
  rintro G ⟨ω, hω, rfl⟩
  let x := schubertPolarLift u v w hb ω
  have hx : x ∈ Icc 0 1 := schubertPolarLift_mem_Icc u v w hb ω
  have hface : x ∈ sourceCoordinateFaces (2 * (n * n)) := by
    have hi : ∃ i, ¬ ((ω.1 i : ℝ) ∈ Ioo 0 1) := Classical.not_forall.mp hω
    obtain ⟨i, hi⟩ := hi
    let j := finCongr (schubertWords_dimension u v w hb)
      (sourceIndexEquiv (schubertWords u v w) (.inl i))
    refine ⟨hx, j, ?_⟩
    change schubertPolarLift u v w hb ω j = 0 ∨ schubertPolarLift u v w hb ω j = 1
    rw [schubertPolarLift_radial u v w hb ω i]
    have hs := (ω.1 i).property
    change ¬(0 < (ω.1 i : ℝ) ∧ (ω.1 i : ℝ) < 1) at hi
    rcases not_and_or.mp hi with hzer | hone
    · exact Or.inl (le_antisymm (not_lt.mp hzer) hs.1)
    · exact Or.inr (le_antisymm hs.2 (not_lt.mp hone))
  refine ⟨x, hface, ?_⟩
  have h := evSchub_wrap u v w hb x hx
  rw [wrapSchubertSource_schubertPolarLift u v w hb ω] at h
  exact h.symm

/-- Almost every evaluation fiber is finite, interior and regular, with the Schubert count. -/
theorem evSchub_fiber_ae {n : ℕ} (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) :
    ∀ᵐ G : UnitaryPair n ∂unitaryPairHaar n,
      (evSchubFiber u v w G).Finite ∧ Nat.card (evSchubFiber u v w G) = schubertCoefficient u v w ∧
      ∀ ω ∈ evSchubFiber u v w G,
        ω ∈ polarParameterInterior (schubertWords u v w) ∧
        ∃ e : (Fin (2 * (n * n)) → ℝ) ≃L[ℝ] (Fin (2 * (n * n)) → ℝ),
          fderiv ℝ (unitaryTranslateCoords G ∘ schubertIncidence u v w hb)
              (schubertPolarLift u v w hb ω) = e.toContinuousLinearMap := by
  have hnpos : 0 < n := by omega
  have hboundary : ∀ᵐ G ∂unitaryPairHaar n,
      G ∉ evSchub u v w '' (polarParameterInterior (schubertWords u v w))ᶜ := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      measure_evSchub_boundary hnpos u v w hb (unitaryPairHaar n)
  filter_upwards [hboundary, unitaryIntersectionCount_spec n hn u v w hb,
    ae_schubertFiber_coordinate_regular hnpos u v w hb (unitaryPairHaar n)]
    with G hbdy hcount hregular
  have hInterior : evSchubFiber u v w G ⊆ polarParameterInterior (schubertWords u v w) := by
    intro ω hω
    by_contra h
    exact hbdy ⟨ω, h, hω⟩
  let e := evSchubFiberEquiv u v w G hInterior
  have : Finite (unitarySchubertIntersection u v w G) := hcount.1.to_subtype
  let : Finite (evSchubFiber u v w G) := Finite.of_injective e e.injective
  refine ⟨Set.toFinite _, (Nat.card_congr e).trans hcount.2.1, ?_⟩
  intro ω hω
  refine ⟨hInterior hω, ?_⟩
  let x := schubertPolarLift u v w hb ω
  have hx := schubertPolarLift_mem_Icc u v w hb ω
  have hWrap := evSchub_wrap u v w hb x hx
  rw [wrapSchubertSource_schubertPolarLift u v w hb ω] at hWrap
  have hdet := hregular x hx (hWrap.symm.trans hω)
  refine ⟨ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ hdet, ?_⟩
  simp only [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero, x]

/-- The real lift is smooth up to every face, and the circle-valued source has
the indicated finite regular interior fibers almost everywhere. -/
theorem compactEvaluation_spec {n : ℕ} (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) :
    ContDiff ℝ ⊤ (schubertIncidence u v w hb) ∧
    ∀ᵐ G : UnitaryPair n ∂unitaryPairHaar n,
      (evSchubFiber u v w G).Finite ∧ Nat.card (evSchubFiber u v w G) = schubertCoefficient u v w ∧
      ∀ ω ∈ evSchubFiber u v w G,
        ω ∈ polarParameterInterior (schubertWords u v w) ∧
        ∃ e : (Fin (2 * (n * n)) → ℝ) ≃L[ℝ] (Fin (2 * (n * n)) → ℝ),
          fderiv ℝ (unitaryTranslateCoords G ∘ schubertIncidence u v w hb)
              (schubertPolarLift u v w hb ω) = e.toContinuousLinearMap :=
  ⟨contDiff_schubertIncidence ⊤ u v w hb, evSchub_fiber_ae hn u v w hb⟩

end CompactIncidence
