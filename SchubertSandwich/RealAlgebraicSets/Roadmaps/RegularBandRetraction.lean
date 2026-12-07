import Mathlib.Topology.Connected.PathConnected
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RegularBandInvariance

/-! # Level retraction on a compact regular band

The controlled lift flows every point to the chosen level. Its trajectory
lies in the band, so the retraction preserves connected components and
gives a connected slice of each component.
-/

namespace RealAlgebraicSets

open Set Metric
open scoped NNReal Interval

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [Fintype J]

private theorem mul_mem_uIcc_zero {d t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t * d ∈ [[0, d]] := by
  by_cases hd : 0 ≤ d
  · rw [uIcc_of_le hd]
    exact ⟨mul_nonneg ht.1 hd, by simpa using mul_le_mul_of_nonneg_right ht.2 hd⟩
  · rw [uIcc_of_ge (le_of_not_ge hd)]
    exact ⟨by simpa using mul_le_mul_of_nonpos_right ht.2 (le_of_not_ge hd),
      mul_nonpos_of_nonneg_of_nonpos ht.1 (le_of_not_ge hd)⟩

/-- The regular band can be retracted continuously to any of its levels by
paths inside the band. -/
theorem exists_regularBandRetraction {p : I → E → ℝ} {q : J → E → ℝ} {G : E → ℝ}
    (hp : ∀ i, ContDiff ℝ 2 (p i)) (hq : ∀ j, ContDiff ℝ 2 (q j)) (hG : ContDiff ℝ 2 G)
    {l u c : ℝ} (hc : c ∈ Icc l u) (hK : IsCompact (basicClosedSet p q ∩ G ⁻¹' Icc l u))
    (hreg : ∀ x ∈ basicClosedSet p q ∩ G ⁻¹' Icc l u, RegularActiveLevel p q G x) :
    let K := basicClosedSet p q ∩ G ⁻¹' Icc l u
    ∃ r : E → E, ContinuousOn r K ∧ MapsTo r K (K ∩ G ⁻¹' {c}) ∧
      EqOn r id (K ∩ G ⁻¹' {c}) ∧ ∀ x ∈ K, JoinedIn K x (r x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let K := basicClosedSet p q ∩ G ⁻¹' Icc l u
  obtain ⟨W, hW, hKW, v, hv, hvs, ⟨C, hC⟩, hvW⟩ :=
    exists_compact_controlledLevelField hp hq hG hK (fun x hx => hx.1.2) hreg
  obtain ⟨R, hr, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  let R' : ℝ≥0 := ⟨R, hr.le⟩
  have hball : K ⊆ closedBall 0 R' := hKR.trans ball_subset_closedBall
  let T := u - l + 1
  have hT : 0 < T := by linarith [hc.1, hc.2]
  obtain ⟨F, hF, hD⟩ := exists_bounded_time_flow hv.continuous hvs hC (r := R') hT.le
  let r (x : E) := F (x, c - G x)
  have htime (x : E) (hx : x ∈ K) : c - G x ∈ Icc (-T) T := by
    have hxlevel : G x ∈ Icc l u := hx.2
    change -(u - l + 1) ≤ c - G x ∧ c - G x ≤ u - l + 1
    exact ⟨by linarith [hxlevel.2, hc.1], by linarith [hxlevel.1, hc.2]⟩
  have hzero : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le, hT.le⟩
  have hflow (x : E) (hx : x ∈ K) (t : ℝ) (ht : t ∈ [[0, c - G x]]) :
      F (x, t) ∈ K ∧ G (F (x, t)) = G x + t := by
    let A := [[(0 : ℝ), c - G x]]
    have hA : A ⊆ Icc (-T) T := uIcc_subset_Icc hzero (htime x hx)
    have hcont : ContinuousOn (fun s => F (x, s)) A := hF.comp
      (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hball hx, hA hs⟩)
    have hcalc (s : ℝ) (hs : s ∈ A) : G x + s ∈ Icc l u := by
      have h := uIcc_subset_Icc (a₂ := l - G x) (b₂ := u - G x)
        (show (0 : ℝ) ∈ Icc (l - G x) (u - G x) from ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩)
        (show c - G x ∈ Icc (l - G x) (u - G x) from ⟨by linarith [hc.1], by linarith [hc.2]⟩) hs
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hinit := (hD x (hball hx)).1
    have hinv := controlledLevelFlow_invariant (v := v) (G := G) (γ := fun s => F (x, s))
      (fun i => (hp i).differentiable (by norm_num)) (fun j => (hq j).differentiable (by norm_num))
      (hG.differentiable (by norm_num)) hW hKW hvW hcont
      (fun s hs => by
        have hsi := hA ⟨hs.1.le, hs.2.le⟩
        have hat : s ∈ Ioo (-T) T := by
          have hmin := (hA (show min 0 (c - G x) ∈ A from ⟨le_rfl, min_le_max⟩)).1
          have hmax := (hA (show max 0 (c - G x) ∈ A from ⟨min_le_max, le_rfl⟩)).2
          exact ⟨hmin.trans_lt hs.1, hs.2.trans_le hmax⟩
        exact ((hD x (hball hx)).2 s hsi).hasDerivAt (Icc_mem_nhds hat.1 hat.2))
      (t₀ := 0) left_mem_uIcc (hinit.symm ▸ hx.1)
      (fun s hs => by simpa [hinit] using hcalc s hs) t ht
    have hlev : G (F (x, t)) = G x + t := by simpa [hinit] using hinv.2
    have hmem : G (F (x, t)) ∈ Icc l u := hlev.symm ▸ hcalc t ht
    exact ⟨⟨hinv.1, hmem⟩, hlev⟩
  refine ⟨r, hF.comp (continuousOn_id.prodMk (continuousOn_const.sub hG.continuous.continuousOn))
    (fun x hx => ⟨hball hx, htime x hx⟩), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hy, hlev⟩ := hflow x hx (c - G x) right_mem_uIcc
    exact ⟨hy, by simp [r, hlev]⟩
  · intro x hx
    have hxlev : G x = c := hx.2
    simpa [r, hxlev] using (hD x (hball hx.1)).1
  · intro x hx
    refine ⟨{
      toFun := fun t => F (x, (t : ℝ) * (c - G x))
      continuous_toFun := (hF.comp_continuous ?_ ?_)
      source' := by simpa using (hD x (hball hx)).1
      target' := by simp [r]
    }, fun t => (hflow x hx _ (mul_mem_uIcc_zero t.property)).1⟩
    · fun_prop
    · intro t
      exact ⟨hball hx, uIcc_subset_Icc hzero (htime x hx) (mul_mem_uIcc_zero t.property)⟩

/-- Every connected component of a compact regular band has a nonempty,
connected slice at each level of the band. -/
theorem regularBand_component_fiber_isConnected {p : I → E → ℝ} {q : J → E → ℝ} {G : E → ℝ}
    (hp : ∀ i, ContDiff ℝ 2 (p i)) (hq : ∀ j, ContDiff ℝ 2 (q j)) (hG : ContDiff ℝ 2 G)
    {l u c : ℝ} (hc : c ∈ Icc l u) (hK : IsCompact (basicClosedSet p q ∩ G ⁻¹' Icc l u))
    (hreg : ∀ x ∈ basicClosedSet p q ∩ G ⁻¹' Icc l u, RegularActiveLevel p q G x)
    {x : E} (hx : x ∈ basicClosedSet p q ∩ G ⁻¹' Icc l u) :
    let K := basicClosedSet p q ∩ G ⁻¹' Icc l u
    IsConnected (connectedComponentIn K x ∩ G ⁻¹' {c}) := by
  let K := basicClosedSet p q ∩ G ⁻¹' Icc l u
  let C := connectedComponentIn K x
  obtain ⟨r, hr, hmap, hid, hpath⟩ := exists_regularBandRetraction hp hq hG hc hK hreg
  have hCK : C ⊆ K := connectedComponentIn_subset K x
  have himage : r '' C = C ∩ G ⁻¹' {c} := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨γ, hγ⟩ := hpath a (hCK ha)
      have hγa : a ∈ range γ := ⟨0, γ.source⟩
      have hγK : range γ ⊆ K := by rintro _ ⟨t, rfl⟩; exact hγ t
      have hy := (isPreconnected_range γ.continuous).subset_connectedComponentIn hγa hγK
        (show r a ∈ range γ from ⟨1, γ.target⟩)
      have heq : C = connectedComponentIn K a := connectedComponentIn_eq ha
      exact ⟨heq.symm ▸ hy, (hmap (hCK ha)).2⟩
    · intro hy
      exact ⟨y, hy.1, hid ⟨hCK hy.1, hy.2⟩⟩
  change IsConnected (C ∩ G ⁻¹' {c})
  rw [← himage]
  exact (isConnected_connectedComponentIn_iff.mpr hx).image r (hr.mono hCK)

end RealAlgebraicSets
