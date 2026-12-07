import SchubertSandwich.RealAlgebraicSets.Roadmaps.CurveSelectionTrace
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableComponentCover
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Definable connectedness of compact real sets -/

namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet

variable {n : ℕ}

private theorem mem_ball_iff_coords {x y : Fin n → ℝ} {r : ℝ} (hr : 0 < r) :
    y ∈ Metric.ball x r ↔ ∀ i, |y i - x i| < r := by
  simp only [Metric.mem_ball, dist_pi_lt_iff hr, Real.dist_eq]

private theorem exists_open_trace {A U : Set (Fin n → ℝ)} (hU : BoxOpenWithin A U) :
    ∃ V : Set (Fin n → ℝ), IsOpen V ∧ A ∩ V = A ∩ U := by
  classical
  choose r hr hnear using fun x : ↥(A ∩ U) => hU _ x.property
  let V := ⋃ x : ↥(A ∩ U), Metric.ball (x : Fin n → ℝ) (r x)
  refine ⟨V, isOpen_iUnion fun _ => Metric.isOpen_ball, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hyV⟩
    obtain ⟨x, hx⟩ := mem_iUnion.mp hyV
    exact ⟨hy, hnear x y hy ((mem_ball_iff_coords (hr x)).mp hx)⟩
  · intro h
    exact ⟨h.1, mem_iUnion.mpr ⟨⟨y, h⟩, Metric.mem_ball_self (hr ⟨y, h⟩)⟩⟩

/-- Ordinary connectedness implies definable connectedness over the reals. -/
theorem isDefinablyConnected_of_isConnected {A : Set (Fin n → ℝ)} (hA : IsConnected A) :
    IsDefinablyConnected A := by
  refine ⟨hA.1, ?_⟩
  intro U V hU hV hcover hd hneU hneV
  obtain ⟨U', hu, heU⟩ := exists_open_trace hU
  obtain ⟨V', hv, heV⟩ := exists_open_trace hV
  have hc : A ⊆ U' ∪ V' := by
    intro x hx
    rcases hcover hx with hu | hv
    · exact Or.inl (show x ∈ A ∩ U' from heU.symm ▸ ⟨hx, hu⟩).2
    · exact Or.inr (show x ∈ A ∩ V' from heV.symm ▸ ⟨hx, hv⟩).2
  obtain ⟨x, hx, hxu, hxv⟩ := hA.2 U' V' hu hv hc (heU.symm ▸ hneU) (heV.symm ▸ hneV)
  exact Set.disjoint_left.mp hd
    (show x ∈ A ∩ U.points from heU ▸ ⟨hx, hxu⟩)
    (show x ∈ A ∩ V.points from heV ▸ ⟨hx, hxv⟩)

private theorem exists_definable_open_neighborhood {A U : Set (Fin n → ℝ)}
    (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ V : PolynomiallyDefinableSet ℝ n, IsOpen V.points ∧ A ⊆ V.points ∧ V.points ⊆ U := by
  classical
  choose r hr hball using fun x : A => Metric.isOpen_iff.mp hU x (hAU x.property)
  have hAll : A ⊆ ⋃ x : A, Metric.ball (x : Fin n → ℝ) (r x) := fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hAll
  let desc (x : A) := (pointDescription (x : Fin n → ℝ)).boxNeighborhood (r x)
  have hdesc (x : A) : (desc x).points = Metric.ball (x : Fin n → ℝ) (r x) := by
    ext y
    rw [mem_ball_iff_coords (hr x)]
    change y ∈ ((pointDescription (x : Fin n → ℝ)).boxNeighborhood (r x)).points ↔ _
    rw [mem_boxNeighborhood_iff]
    simp only [mem_pointDescription]
    constructor
    · rintro ⟨_, z, rfl, hz⟩
      exact fun i => abs_sub_comm (x.val i) (y i) ▸ hz i
    · intro hy
      exact ⟨hr x, x, rfl, fun i => abs_sub_comm (y i) (x.val i) ▸ hy i⟩
  obtain ⟨V, hV⟩ := exists_definable_finset_iUnion desc s
  refine ⟨V, ?_, ?_, ?_⟩ <;> simp only [hV, hdesc]
  · exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  · exact hs
  · exact iUnion₂_subset fun x _ => hball x

private theorem boxOpenWithin_of_isOpen (A : Set (Fin n → ℝ)) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) :
    BoxOpenWithin A U := by
  intro x hx
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hU x hx.2
  exact ⟨δ, hδ, fun y _ hy => hsub ((mem_ball_iff_coords hδ).mpr hy)⟩

/-- For a compact set in real coordinates, definable connectedness and
ordinary connectedness agree. Compactness gives finite box covers of
the parts of any purported separation. -/
theorem connected_of_compact_definablyConnected {A : Set (Fin n → ℝ)}
    (hcompact : IsCompact A) (hA : IsDefinablyConnected A) : IsConnected A := by
  refine ⟨hA.1, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro U V hU hV hcover hd
  have noBoth (x : Fin n → ℝ) (hx : x ∈ A) (hu : x ∈ U) (hv : x ∈ V) : False := by
    have hh : x ∈ A ∩ (U ∩ V) := ⟨hx, hu, hv⟩
    rw [hd] at hh
    exact hh
  have hleft : A ∩ U = A ∩ Vᶜ := by
    ext x
    exact ⟨fun h => ⟨h.1, fun hv => noBoth x h.1 h.2 hv⟩,
      fun h => ⟨h.1, (hcover h.1).resolve_right h.2⟩⟩
  have hright : A ∩ V = A ∩ Uᶜ := by
    ext x
    exact ⟨fun h => ⟨h.1, fun hu => noBoth x h.1 hu h.2⟩,
      fun h => ⟨h.1, (hcover h.1).resolve_left h.2⟩⟩
  have hL : IsCompact (A ∩ U) := hleft.symm ▸ hcompact.inter_right hV.isClosed_compl
  have hR : IsCompact (A ∩ V) := hright.symm ▸ hcompact.inter_right hU.isClosed_compl
  obtain ⟨C, hCo, hAC, hCU⟩ := exists_definable_open_neighborhood hL hU inter_subset_right
  obtain ⟨D, hDo, hAD, hDV⟩ := exists_definable_open_neighborhood hR hV inter_subset_right
  have hcod : A ⊆ C.points ∪ D.points := by
    intro x hx
    rcases hcover hx with hxU | hxV
    · exact Or.inl (hAC ⟨hx, hxU⟩)
    · exact Or.inr (hAD ⟨hx, hxV⟩)
  have hdisj : Disjoint (A ∩ C.points) (A ∩ D.points) :=
    Set.disjoint_left.mpr fun x hc hd => noBoth x hc.1 (hCU hc.2) (hDV hd.2)
  exact (hA.subset_or_subset C D (boxOpenWithin_of_isOpen A hCo)
    (boxOpenWithin_of_isOpen A hDo) hcod hdisj).imp (fun h => h.trans hCU) (fun h => h.trans hDV)

end RealAlgebraicSets
