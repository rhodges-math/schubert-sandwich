import SchubertSandwich.RealAlgebraicSets.Roadmaps.BoxTopology
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinablyConnectedMaps

/-! # Continuity for product boxes -/

namespace RealAlgebraicSets

open Set
open scoped Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {m n : ℕ}

/-- Ordinary continuity implies continuity for the coordinate-box descriptions. -/
theorem boxContinuousOn_of_continuousOn {f : (Fin m → K) → Fin n → K} {A : Set (Fin m → K)}
    (h : ContinuousOn f A) : BoxContinuousOn f A := by
  intro x hx ε hε
  let U : Set (Fin n → K) := Set.univ.pi fun i => Ioo (f x i - ε) (f x i + ε)
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hxU : f x ∈ U := fun i _ => ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
  have hFx := (h x hx).preimage_mem_nhdsWithin (hU.mem_nhds hxU)
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hFx
  obtain ⟨W, hWV, hW, hxW⟩ := mem_nhds_iff.mp hV
  obtain ⟨δ, hδ, hbox⟩ := exists_box_subset_of_isOpen hW hxW
  refine ⟨δ, hδ, fun y hy hnear i => ?_⟩
  have hz := hsub ⟨hWV (hbox y hnear), hy⟩ i (mem_univ i)
  exact abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩

end RealAlgebraicSets
