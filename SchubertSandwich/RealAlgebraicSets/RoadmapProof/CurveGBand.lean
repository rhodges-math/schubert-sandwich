import SchubertSandwich.RealAlgebraicSets.RoadmapProof.Interfaces
import SchubertSandwich.RealAlgebraicSets.Roadmaps.PseudocriticalWeakLevel
import SchubertSandwich.RealAlgebraicSets.Roadmaps.FiniteDefinableComponents
import SchubertSandwich.RealAlgebraicSets.Roadmaps.CompactComponentComparison
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableHeightRestrictions

/-! # Connected components in bands around exceptional heights

The pseudo-critical heights ensure that each component of a band around a distinguished value
meets the fiber over that value. This supplies the second defining property of the distinguished
curves.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set MvPolynomial PolynomialSystems RealAlgebraicSets

/-- The band clause of `CurveSegments` for a fixed set of exceptional heights. -/
def CurveBandProperty {k : ℕ} (V : Set (EuclideanSpace ℝ (Fin (k + 1)))) (H : Finset ℝ) : Prop :=
  ∀ a b c, c ∈ Icc a b → (H : Set ℝ) ∩ Icc a b ⊆ {c} →
    ∀ x ∈ firstBand V a b,
      (connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c}).Nonempty ∧
      ∀ z ∈ connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c},
        connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c} =
          connectedComponentIn (firstFiber V c) z

/-- Enlarging the exceptional set weakens the band clause. -/
theorem CurveBandProperty.mono {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin (k + 1)))} {H H' : Finset ℝ}
    (h : CurveBandProperty V H) (hH : H ⊆ H') : CurveBandProperty V H' := by
  intro a b c hc hone
  exact h a b c hc (fun y hy => hone ⟨Finset.mem_coe.mpr (hH hy.1), hy.2⟩)

/-- Connected components in a preimage under a homeomorphism. -/
theorem connectedComponentIn_preimage_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (S : Set Y) {x : X} (hx : e x ∈ S) :
    connectedComponentIn (e ⁻¹' S) x = e ⁻¹' connectedComponentIn S (e x) := by
  have h := e.image_connectedComponentIn (s := e ⁻¹' S) (x := x) hx
  rw [e.image_preimage] at h
  rw [← h, e.preimage_image]

/-- Coordinates of Euclidean space as a homeomorphism. -/
noncomputable abbrev euclidCoords (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
  PiLp.homeomorph 2 (fun _ : Fin n => ℝ)

/-- Reading a Euclidean coordinate gives the corresponding function value. -/
@[simp] private theorem euclidCoords_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    euclidCoords n x = x.ofLp := rfl

/-- A compact real set: closed and coordinatewise bounded. -/
theorem isCompact_of_closed_coord_bounded {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsClosed S)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ x ∈ S, ∀ i, |x i| ≤ r) : IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded hS ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨r, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hr).2 fun i => by
    simpa [Real.norm_eq_abs] using hb x hx i

/-- **Band lemma.** The band clause, with the count of pseudo-critical heights. -/
theorem exists_bandProperty (k d : ℕ) (p : MvPolynomial (Fin (k + 1)) ℝ)
    (hp : p.totalDegree ≤ d) (hV : Bornology.IsBounded (algebraicZeroSet p)) :
    ∃ H : Finset ℝ,
      H.card ≤ ∑ j : Fin (k + 1 + 1), (1 + 1) ^ j.val * ((2 * d + 4) * (j.val + 1)) ^ (k + 1) ∧
      CurveBandProperty (algebraicZeroSet p) H := by
  classical
  let : IsRealClosed ℝ := isRealClosed_real
  let n := k + 1
  let q : Fin 1 → MvPolynomial (Fin n) ℝ := fun _ => -(p ^ 2)
  let g : MvPolynomial (Fin n) ℝ := X 0
  have hU : ∀ y : Fin n → ℝ, (∀ j, 0 ≤ eval y (q j)) ↔ eval y p = 0 := by
    intro y
    simp only [q, eval_neg, eval_pow, Left.nonneg_neg_iff, forall_const]
    constructor
    · intro h; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h (sq_nonneg _))
    · intro h; simp [h]
  obtain ⟨r, hr⟩ := (isBounded_iff_forall_norm_le).1 hV
  have hr0 : 0 ≤ max r 0 := le_max_right _ _
  have hbd : ∀ y : Fin n → ℝ, (∀ j, 0 ≤ eval y (q j)) → ∀ i, |y i| ≤ max r 0 := by
    intro y hy i
    have hy' : WithLp.toLp 2 y ∈ algebraicZeroSet p := by
      change eval (WithLp.ofLp (WithLp.toLp 2 y)) p = 0
      rw [WithLp.ofLp_toLp]; exact (hU y).1 hy
    have h1 := PiLp.norm_apply_le (WithLp.toLp 2 y) i
    have h2 := hr _ hy'
    simp only [Real.norm_eq_abs] at h1
    exact (h1.trans h2).trans (le_max_left _ _)
  have hd : 2 < 2 * d + 4 := by omega
  have heven : Even (2 * d + 4) := ⟨d + 2, by ring⟩
  have hq : ∀ i, (q i).totalDegree < 2 * d + 4 := by
    intro i
    simp only [q, totalDegree_neg]
    exact (totalDegree_pow p 2).trans_lt (by nlinarith)
  have hg : g.totalDegree < 2 * d + 4 := by simp [g, totalDegree_X]
  obtain ⟨H, hHfin, hcount, hslice⟩ := exists_pseudocritical_weak_level_set
    hasQuadraticFactors_real (RingHom.id ℝ) strictMono_id q g hd heven hq hg hr0 hbd
  refine ⟨hHfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card H hHfin]; exact hcount
  intro a b c hc hone x hx
  let U : Set (Fin n → ℝ) := {y | ∀ j, 0 ≤ eval y (q j)}
  let Bd : Set (Fin n → ℝ) := {y ∈ U | eval y g ∈ Icc a b}
  let Lv : Set (Fin n → ℝ) := U ∩ (fun y => eval y g) ⁻¹' {c}
  let e := euclidCoords n
  have hBand : firstBand (algebraicZeroSet p) a b = e ⁻¹' Bd := by
    ext y
    simp [firstBand, Bd, U, algebraicZeroSet, hU, g, e]
    all_goals rfl
  have hFiber : firstFiber (algebraicZeroSet p) c = e ⁻¹' Lv := by
    ext y
    simp [firstFiber, Lv, U, algebraicZeroSet, hU, g, e]
    all_goals first | rfl | exact fun _ => Iff.rfl
  have hcont : Continuous fun y : Fin n → ℝ => eval y p := MvPolynomial.continuous_eval p
  have hUeq : U = {y | eval y p = 0} := by ext y; exact hU y
  have hBdc : IsCompact Bd := by
    refine isCompact_of_closed_coord_bounded ?_ hr0 (fun y hy => hbd y hy.1)
    have : Bd = {y | eval y p = 0} ∩ (fun y : Fin n → ℝ => y 0) ⁻¹' Icc a b := by
      ext y; simp [Bd, U, hU, g]; tauto
    rw [this]
    exact (isClosed_eq hcont continuous_const).inter (isClosed_Icc.preimage (continuous_apply 0))
  have hLvc : IsCompact Lv := by
    refine isCompact_of_closed_coord_bounded ?_ hr0 (fun y hy => hbd y hy.1)
    have : Lv = {y | eval y p = 0} ∩ (fun y : Fin n → ℝ => y 0) ⁻¹' {c} := by
      ext y; simp [Lv, U, hU, g]
      all_goals first | rfl | exact fun _ => Iff.rfl
    rw [this]
    exact (isClosed_eq hcont continuous_const).inter (isClosed_singleton.preimage
      (continuous_apply 0))
  -- a definable description of the band and a definable component through `e x`
  obtain ⟨A, hA⟩ := exists_definable_basicPolynomialPoints
    (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) ℝ) q
  obtain ⟨T, hT⟩ := exists_definable_closed_height_band A g a b
  have hTBd : T.points = Bd := by
    rw [hT, hA]; ext y; simp [Bd, U, basicPolynomialPoints]
  obtain ⟨m, C, hC, -, hcover⟩ := exists_finite_definable_component_cover hasQuadraticFactors_real T
  have hxBd : e x ∈ Bd := by rw [hBand] at hx; exact hx
  have hxT : e x ∈ ⋃ i, (C i).points := by rw [hcover, hTBd]; exact hxBd
  obtain ⟨i, hi⟩ := mem_iUnion.1 hxT
  have hCi : IsDefinableComponent Bd (C i).points := hTBd ▸ hC i
  have hCeq : (C i).points = connectedComponentIn Bd (e x) :=
    definableComponent_eq_connected hBdc hCi hi
  have hone' : H ∩ Icc a b ⊆ {c} := by simpa using hone
  have hlevel := hslice hc hone' (C i) hCi
  have hccBand : connectedComponentIn (firstBand (algebraicZeroSet p) a b) x ∩ {y | y 0 = c} =
      e ⁻¹' ((C i).points ∩ (fun y => eval y g) ⁻¹' {c}) := by
    rw [hBand, connectedComponentIn_preimage_homeomorph e Bd hxBd, ← hCeq]
    ext y; simp [g, e]
  rw [hccBand]
  constructor
  · obtain ⟨w, hw⟩ := hlevel.2.1.1
    exact ⟨e.symm w, by simpa using hw⟩
  · intro z hz
    have hz' : e z ∈ (C i).points ∩ (fun y => eval y g) ⁻¹' {c} := hz
    have hEq := definableComponent_eq_connected hLvc hlevel hz'
    rw [hFiber, connectedComponentIn_preimage_homeomorph e Lv (hlevel.1 hz'), ← hEq]

end RealAlgebraicSets.RoadmapProof
