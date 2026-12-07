import SchubertSandwich.RealAlgebraicSets.RoadmapProof.Interfaces
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.AssemblyPaths
import SchubertSandwich.RealAlgebraicSets.Roadmaps.EuclideanVariation
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RoadmapChains

/-! # From coordinate arcs to piecewise smooth paths

A sub-arc of a coordinate arc, between any two of its points and in either direction, is a piecewise
smooth path whose length is at most the length of the whole arc. The whole arc has length at most
`k * (2 * D)` when it lies in the unit ball. A chain of arcs, consecutive ones meeting,
joins its ends by
the concatenation of sub-arcs. Finally, two points of a component of a set covered by arcs are
joined by
such a chain, with at most as many links as there are arcs.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set Polynomial Filter Topology
open scoped ENNReal

/-- An arc in the unit ball has length at most `k * (2 * D)`: each coordinate has range of width
at most
`2`, and its equation has degree at most `D` in the parameter. -/
theorem CoordinateArc.variation_le {k D : ℕ} (γ : CoordinateArc k D)
    (hball : γ.image ⊆ Metric.closedBall 0 1) :
    eVariationOn γ.path (Icc γ.lo γ.hi) ≤ ((k * (2 * D) : ℕ) : ℝ≥0∞) := by
  have himage : ∀ j, MapsTo (fun t => γ.path t j) (Icc γ.lo γ.hi) (Icc (-1) 1) := by
    intro j t ht
    have hn : ‖γ.path t‖ ≤ 1 := by
      simpa using hball ⟨t, ht, rfl⟩
    have := (PiLp.norm_apply_le (γ.path t) j).trans hn
    rw [Real.norm_eq_abs] at this
    exact abs_le.mp this
  have hne : ∀ j, Bivariate.swap (γ.eqn j) ≠ 0 := by
    intro j h
    apply γ.eqn_ne j
    simpa [Bivariate.swap_swap_apply] using congrArg Bivariate.swap h
  have hrel : ∀ j, ∀ t ∈ Icc γ.lo γ.hi,
      ((Bivariate.swap (γ.eqn j)).map (evalRingHom (γ.path t j))).eval t = 0 := by
    intro j t ht
    rw [map_evalRingHom_eval, ← coe_aevalAeval_eq_evalEval, Bivariate.aevalAeval_swap,
      coe_aevalAeval_eq_evalEval]
    exact γ.root t ht j
  refine (RealAlgebraicSets.euclideanVariation_le_of_polyRelations γ.path γ.continuousOn
    (fun _ => -1) (fun _ => 1) himage _ hne hrel).trans ?_
  calc
    _ ≤ ∑ _j : Fin k, (D : ℝ≥0∞) * 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hD : ((Bivariate.swap (γ.eqn j)).natDegree : ℝ≥0∞) ≤ D := by
        exact_mod_cast (γ.eqn_degree j).2
      have h2 : ENNReal.ofReal (1 - -1) = 2 := by norm_num
      rw [h2]
      gcongr
    _ = ((k * (2 * D) : ℕ) : ℝ≥0∞) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- A coordinate arc is continuously differentiable at every interior parameter outside a finite
set. -/
theorem CoordinateArc.exists_finite_contDiffAt {k D : ℕ} (γ : CoordinateArc k D) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ z ∈ Ioo γ.lo γ.hi, z ∉ B → ContDiffAt ℝ 1 γ.path z := by
  obtain ⟨B, hBf, -, hB⟩ := RealAlgebraicSets.exists_smooth_coordinate_curve_cuts γ.path
    γ.continuousOn γ.eqn γ.eqn_ne γ.eqn_degree γ.root
  refine ⟨B, hBf, fun z hz hzB => ?_⟩
  have hU : IsOpen (Ioo γ.lo γ.hi ∩ Bᶜ) := isOpen_Ioo.inter hBf.isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z ⟨hz, hzB⟩
  rw [Real.ball_eq_Ioo] at hball
  have hd := (hB (l := z - ε) (r := z + ε) (by linarith)
    (fun w hw => Ioo_subset_Icc_self (hball hw).1)
    (Set.disjoint_left.mpr fun w hw hwB => (hball hw).2 hwB)).1
  exact hd.contDiffAt (Ioo_mem_nhds (by linarith) (by linarith))

/-- Any two points of a coordinate arc are joined, along the arc, by a piecewise smooth path whose
length is at most the length of the whole arc. -/
theorem CoordinateArc.piecewisePath {k D : ℕ} (γ : CoordinateArc k D)
    {S : Set (EuclideanSpace ℝ (Fin k))} (hS : γ.image ⊆ S) {L : ℝ≥0∞}
    (hL : eVariationOn γ.path (Icc γ.lo γ.hi) ≤ L) {x y : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ γ.image) (hy : y ∈ γ.image) : PiecewisePath S x y L := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  set φ : ℝ → ℝ := fun u => s + u * (t - s) with hφ
  have hmaps : MapsTo φ (Icc 0 1) (Icc γ.lo γ.hi) := by
    intro u hu
    have e : φ u = (1 - u) * s + u * t := by simp only [hφ]; ring
    rw [e]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.2 hu.2),
        mul_le_mul_of_nonneg_left ht.1 hu.1]
    · nlinarith [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.2 hu.2),
        mul_le_mul_of_nonneg_left ht.2 hu.1]
  have hφc : Continuous φ := by fun_prop
  refine ⟨γ.path ∘ φ, γ.continuousOn.comp hφc.continuousOn hmaps,
    fun u hu => hS ⟨φ u, hmaps hu, rfl⟩, by simp [hφ], by simp [hφ], ?_, ?_⟩
  · rcases le_total s t with hst | hst
    · refine (eVariationOn.comp_le_of_monotoneOn γ.path φ (fun a _ b _ hab => ?_) hmaps).trans hL
      have := mul_le_mul_of_nonneg_right hab (sub_nonneg.2 hst)
      simp only [hφ]; linarith
    · refine (eVariationOn.comp_le_of_antitoneOn γ.path φ (fun a _ b _ hab => ?_) hmaps).trans hL
      have := mul_le_mul_of_nonpos_right hab (sub_nonpos.2 hst)
      simp only [hφ]; linarith
  · by_cases hst : s = t
    · refine ⟨∅, finite_empty, fun u _ _ => ?_⟩
      refine (contDiffAt_const (c := γ.path s)).congr_of_eventuallyEq
        (Eventually.of_forall fun w => ?_)
      simp [hφ, hst]
    obtain ⟨B, hBf, hB⟩ := γ.exists_finite_contDiffAt
    have hinj : Function.Injective φ := by
      intro a b hab
      have hts : t - s ≠ 0 := sub_ne_zero.2 (Ne.symm hst)
      have : a * (t - s) = b * (t - s) := by simp only [hφ] at hab; linarith
      exact mul_right_cancel₀ hts this
    refine ⟨φ ⁻¹' (B ∪ {γ.lo, γ.hi}), (hBf.union (toFinite _)).preimage hinj.injOn,
      fun u hu huK => ?_⟩
    simp only [mem_preimage, mem_union, mem_insert_iff, mem_singleton_iff, not_or] at huK
    obtain ⟨huB, hlo, hhi⟩ := huK
    have hmem := hmaps (Ioo_subset_Icc_self hu)
    refine ContDiffAt.comp u (hB (φ u) ⟨lt_of_le_of_ne hmem.1 (Ne.symm hlo),
      lt_of_le_of_ne hmem.2 hhi⟩ huB) ?_
    exact contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)

/-- Along a chain of sets, consecutive ones meeting, two points of the first and last sets are
joined by
concatenated paths, one inside each set of the chain. -/
theorem piecewisePath_of_chain {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (piece : ι → Set E) {S : Set E} {L : ℝ≥0∞}
    (hpiece : ∀ i, ∀ x ∈ piece i, ∀ y ∈ piece i, PiecewisePath S x y L) :
    ∀ (n : ℕ) (seq : Fin (n + 1) → ι),
      (∀ j : Fin n, (piece (seq j.castSucc) ∩ piece (seq j.succ)).Nonempty) →
      ∀ x ∈ piece (seq 0), ∀ y ∈ piece (seq (Fin.last n)),
        PiecewisePath S x y (((n + 1 : ℕ) : ℝ≥0∞) * L) := by
  intro n
  induction n with
  | zero =>
    intro seq _ x hx y hy
    simpa using hpiece (seq 0) x hx y hy
  | succ n ih =>
    intro seq hchain x hx y hy
    obtain ⟨z, hz1, hz2⟩ := hchain (Fin.last n)
    have hpath := ih (fun j => seq j.castSucc) (fun j => hchain j.castSucc) x hx z hz1
    have hlast := hpiece _ z hz2 y (by simpa using hy)
    refine (hpath.trans hlast).mono subset_rfl (le_of_eq ?_)
    push_cast
    ring

/-- Two points of a component of a set, both on a finite family of coordinate arcs in the set
(inside
the unit ball) that meets the component in a connected set, are joined inside the component by a
piecewise smooth path of length at most `m * (k * (2 * D))`. -/
theorem piecewisePath_of_arcs {k D m : ℕ} {V : Set (EuclideanSpace ℝ (Fin k))}
    (arcs : Fin m → CoordinateArc k D) (hsub : ∀ j, (arcs j).image ⊆ V)
    (hball : V ⊆ Metric.closedBall 0 1) {x y : EuclideanSpace ℝ (Fin k)} (hxV : x ∈ V)
    (hx : x ∈ ⋃ j, (arcs j).image) (hy : y ∈ ⋃ j, (arcs j).image)
    (hyC : y ∈ connectedComponentIn V x)
    (hconn : IsConnected (connectedComponentIn V x ∩ ⋃ j, (arcs j).image)) :
    PiecewisePath (connectedComponentIn V x) x y ((m * (k * (2 * D)) : ℕ) : ℝ≥0∞) := by
  classical
  set C := connectedComponentIn V x with hC
  have hpre : ∀ j, IsPreconnected (arcs j).image := fun j =>
    isPreconnected_Icc.image _ (arcs j).continuousOn
  have hclosed : ∀ j, IsClosed (arcs j).image := fun j =>
    (isCompact_Icc.image_of_continuousOn (arcs j).continuousOn).isClosed
  have hinC : ∀ j, ((arcs j).image ∩ C).Nonempty → (arcs j).image ⊆ C := by
    rintro j ⟨w, hw, hwC⟩
    rw [hC, connectedComponentIn_eq hwC]
    exact (hpre j).subset_connectedComponentIn hw (hsub j)
  let ι := {j : Fin m // ((arcs j).image ∩ C).Nonempty}
  let piece : ι → Set (EuclideanSpace ℝ (Fin k)) := fun i => (arcs i.1).image
  have hunion : (⋃ i, piece i) = C ∩ ⋃ j, (arcs j).image := by
    ext w
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨i, hw⟩
      exact ⟨hinC i.1 i.2 hw, i.1, hw⟩
    · rintro ⟨hwC, j, hw⟩
      exact ⟨⟨j, w, hw, hwC⟩, hw⟩
  have hxC : x ∈ C := mem_connectedComponentIn hxV
  obtain ⟨i0, hi0⟩ := mem_iUnion.mp hx
  obtain ⟨j0, hj0⟩ := mem_iUnion.mp hy
  let a : ι := ⟨i0, x, hi0, hxC⟩
  let b : ι := ⟨j0, y, hj0, hyC⟩
  obtain ⟨n, seq, hn, h0, hlast, hchain⟩ := RealAlgebraicSets.exists_short_intersection_chain piece
    (fun i => hclosed i.1) (by rw [hunion]; exact hconn.isPreconnected)
    (i := a) (j := b) ⟨x, hi0⟩ ⟨y, hj0⟩
  have hpiece : ∀ i, ∀ u ∈ piece i, ∀ v ∈ piece i,
      PiecewisePath C u v ((k * (2 * D) : ℕ) : ℝ≥0∞) := fun i u hu v hv =>
    (arcs i.1).piecewisePath (hinC i.1 i.2) ((arcs i.1).variation_le ((hsub _).trans hball)) hu hv
  have hpath := piecewisePath_of_chain piece hpiece n seq hchain x (by rw [h0]; exact hi0) y
    (by rw [hlast]; exact hj0)
  refine hpath.mono subset_rfl ?_
  have hcard : n + 1 ≤ m := by
    have hι : Fintype.card ι ≤ m := (Fintype.card_le_of_injective (Subtype.val : ι → Fin m)
      Subtype.val_injective).trans_eq (Fintype.card_fin m)
    exact Nat.succ_le_of_lt (lt_of_lt_of_le hn hι)
  rw [← Nat.cast_mul]
  exact_mod_cast Nat.mul_le_mul_right _ hcard

end RealAlgebraicSets.RoadmapProof
