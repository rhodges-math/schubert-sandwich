import SchubertSandwich.RealAlgebraicSets.RoadmapProof.Statement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Piecewise smooth paths on the unit interval

A working notion of path for the assembly: continuous on `[0, 1]`, inside a set, of length at most
`L`,
and continuously differentiable at every interior parameter outside a finite set. Such paths
concatenate
with additive lengths, and every one gives a `BoundedSmoothPath` once its length is bounded by a
natural
number.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set Filter Topology
open scoped ENNReal

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A path on `[0, 1]` inside `S` from `x` to `y` of length at most `L`, continuously differentiable
at every interior parameter outside a finite set. -/
def PiecewisePath (S : Set E) (x y : E) (L : ℝ≥0∞) : Prop :=
  ∃ f : ℝ → E, ContinuousOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) S ∧ f 0 = x ∧ f 1 = y ∧
    eVariationOn f (Icc 0 1) ≤ L ∧
    ∃ K : Set ℝ, K.Finite ∧ ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ K → ContDiffAt ℝ 1 f t

/-- Enlarge the path set and its permitted variation. -/
theorem PiecewisePath.mono {S T : Set E} {x y : E} {L L' : ℝ≥0∞} (h : PiecewisePath S x y L)
    (hST : S ⊆ T) (hL : L ≤ L') : PiecewisePath T x y L' := by
  obtain ⟨f, hc, hm, h0, h1, hv, hs⟩ := h
  exact ⟨f, hc, hm.mono_right hST, h0, h1, hv.trans hL, hs⟩

/-- Concatenation of two piecewise smooth paths adds their lengths. -/
theorem PiecewisePath.trans {S : Set E} {x y z : E} {L L' : ℝ≥0∞} (hf : PiecewisePath S x y L)
    (hg : PiecewisePath S y z L') : PiecewisePath S x z (L + L') := by
  obtain ⟨f, fc, fm, f0, f1, fv, Kf, Kff, fs⟩ := hf
  obtain ⟨g, gc, gm, g0, g1, gv, Kg, Kgf, gs⟩ := hg
  set h : ℝ → E := fun t => if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1) with hh
  have hlo : EqOn h (fun t => f (2 * t)) (Icc 0 (1 / 2)) := by
    intro t ht
    simp only [hh, ite_eq_left ht.2]
  have hhi : EqOn h (fun t => g (2 * t - 1)) (Icc (1 / 2) 1) := by
    intro t ht
    by_cases ht' : t ≤ 1 / 2
    · have : t = 1 / 2 := le_antisymm ht' ht.1
      simp only [hh, ite_eq_left ht']
      subst this
      norm_num [f1, g0]
    · simp only [hh, ite_eq_right ht']
  have mlo : MapsTo (fun t : ℝ => 2 * t) (Icc 0 (1 / 2)) (Icc 0 1) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have mhi : MapsTo (fun t : ℝ => 2 * t - 1) (Icc (1 / 2) 1) (Icc 0 1) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have split : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [split]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (fc.comp (continuous_const.mul continuous_id).continuousOn mlo).congr hlo
    · exact (gc.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
        mhi).congr hhi
  · intro t ht
    rw [split] at ht
    rcases ht with ht | ht
    · rw [hlo ht]; exact fm (mlo ht)
    · rw [hhi ht]; exact gm (mhi ht)
  · rw [hlo ⟨le_rfl, by norm_num⟩]; simpa using f0
  · rw [hhi ⟨by norm_num, le_rfl⟩]; norm_num [g1]
  · have hsum := eVariationOn.Icc_add_Icc h (s := univ) (a := 0) (b := 1 / 2) (c := 1)
      (by norm_num) (by norm_num) (mem_univ _)
    simp only [univ_inter] at hsum
    rw [← hsum]
    gcongr
    · rw [eVariationOn.eq_of_eqOn hlo]
      exact (eVariationOn.comp_le_of_monotoneOn f (fun t : ℝ => 2 * t)
        (fun a _ b _ hab => by linarith) mlo).trans fv
    · rw [eVariationOn.eq_of_eqOn hhi]
      exact (eVariationOn.comp_le_of_monotoneOn g (fun t : ℝ => 2 * t - 1)
        (fun a _ b _ hab => by linarith) mhi).trans gv
  · refine ⟨(fun t => t / 2) '' Kf ∪ (fun t => t / 2 + 1 / 2) '' Kg ∪ {1 / 2},
      ((Kff.image _).union (Kgf.image _)).union (finite_singleton _), ?_⟩
    intro t ht hK
    simp only [mem_union, mem_image, mem_singleton_iff, not_or] at hK
    obtain ⟨⟨hKf, hKg⟩, hhalf⟩ := hK
    rcases lt_or_gt_of_ne hhalf with hlt | hgt
    · have hd : ContDiffAt ℝ 1 (fun t => f (2 * t)) t := by
        refine ContDiffAt.comp t (g := f) (f := fun t : ℝ => 2 * t) ?_
          (contDiffAt_const.mul contDiffAt_id)
        refine fs _ ⟨by linarith [ht.1], by linarith⟩ ?_
        intro hmem
        exact hKf ⟨2 * t, hmem, by ring⟩
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with u hu
      simp only [hh, ite_eq_left (le_of_lt (mem_Iio.mp hu))]
    · have hd : ContDiffAt ℝ 1 (fun t => g (2 * t - 1)) t := by
        refine ContDiffAt.comp t (g := g) (f := fun t : ℝ => 2 * t - 1) ?_
          ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)
        refine gs _ ⟨by linarith, by linarith [ht.2]⟩ ?_
        intro hmem
        exact hKg ⟨2 * t - 1, hmem, by ring⟩
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      simp only [hh, ite_eq_right (not_le.mpr (mem_Ioi.mp hu))]

end General

/-- A piecewise smooth path whose length is bounded by a natural number is a `BoundedSmoothPath`.
The
knots are the parameters where smoothness may fail, together with the two endpoints. -/
theorem PiecewisePath.nonempty_boundedSmoothPath {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin k))}
    {x y : EuclideanSpace ℝ (Fin k)} {N : ℕ} (h : PiecewisePath S x y (N : ℝ≥0∞)) :
    Nonempty (BoundedSmoothPath S x y N) := by
  classical
  obtain ⟨f, fc, fm, f0, f1, fv, K, hK, fs⟩ := h
  set T : Finset ℝ := insert 0 (insert 1 (hK.toFinset.filter (· ∈ Ioo (0 : ℝ) 1))) with hT
  have hTsub : ∀ t ∈ T, t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    simp only [hT, Finset.mem_insert, Finset.mem_filter] at ht
    rcases ht with rfl | rfl | ⟨_, ht⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact Ioo_subset_Icc_self ht
  have h0T : (0 : ℝ) ∈ T := by simp [hT]
  have h1T : (1 : ℝ) ∈ T := by simp [hT]
  have hcard : 2 ≤ T.card := by
    have : ({0, 1} : Finset ℝ) ⊆ T := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      exacts [h0T, h1T]
    simpa using Finset.card_le_card this
  set n := T.card - 1 with hn
  have hTn : T.card = n + 1 := by omega
  set knots : Fin (n + 1) ↪o ℝ := T.orderEmbOfFin hTn with hknots
  have hmem : ∀ i, knots i ∈ T := fun i => T.orderEmbOfFin_mem hTn i
  have hmin : knots 0 = 0 := by
    have := Finset.orderEmbOfFin_zero hTn (Nat.succ_pos n)
    refine (this.trans ?_)
    exact le_antisymm (Finset.min'_le _ _ h0T) ((hTsub _ (Finset.min'_mem _ _)).1)
  have hmax : knots (Fin.last n) = 1 := by
    have := Finset.orderEmbOfFin_last hTn (Nat.succ_pos n)
    simp only [Nat.add_sub_cancel] at this
    refine (this.trans ?_)
    exact le_antisymm ((hTsub _ (Finset.max'_mem _ _)).2) (Finset.le_max' _ _ h1T)
  refine ⟨⟨f, fc, fm, f0, f1, fv, n, knots, knots.strictMono, hmin, hmax, ?_⟩⟩
  intro i t ht
  have ht01 : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (hTsub _ (hmem _)).1 ht.1, lt_of_lt_of_le ht.2 (hTsub _ (hmem _)).2⟩
  have htK : t ∉ K := by
    intro htK
    have htT : t ∈ T := by simp [hT, hK.mem_toFinset.mpr htK, ht01.1, ht01.2]
    obtain ⟨j, rfl⟩ : t ∈ Set.range knots := by
      rw [hknots, Finset.range_orderEmbOfFin]; exact htT
    have h1 := knots.lt_iff_lt.mp ht.1
    have h2 := knots.lt_iff_lt.mp ht.2
    rw [Fin.lt_def] at h1 h2
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  exact (fs t ht01 htK).contDiffWithinAt

end RealAlgebraicSets.RoadmapProof
