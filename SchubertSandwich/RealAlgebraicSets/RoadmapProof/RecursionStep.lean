import SchubertSandwich.RealAlgebraicSets.RoadmapProof.RecursionSlab
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.RecursionSlice

/-! # Recursion of the roadmap: the induction step (Proposition 15.7)

From roadmaps in `ℝ^k` (with `N` arcs per input point and arc degree `D`) and the distinguished
curves of
`CurveSegments` in `ℝ^(k+1)`, build roadmaps in `ℝ^(k+1)`: the curves together with the lifted
roadmaps of
the slices over the distinguished values, whose input points are the given points and the curve
points
over that value.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set

/-- `CurveSegments` with its constant fixed. -/
def CurveSegmentsWith (constant : ℕ) : Prop :=
  ∀ (k d : ℕ) (p : MvPolynomial (Fin (k + 1)) ℝ), p.totalDegree ≤ d →
    Bornology.IsBounded (algebraicZeroSet p) →
    let V := algebraicZeroSet p
    let B := roadmapPathBound (k + 1) d constant
    ∃ (H : Finset ℝ) (m : ℕ) (curves : Fin m → CoordinateArc (k + 1) B),
      H.card ≤ B ∧ m ≤ B ∧
      (∀ j, (curves j).lo < (curves j).hi) ∧
      (∀ j, Disjoint (Ioo (curves j).lo (curves j).hi) (H : Set ℝ)) ∧
      (∀ j, ∀ t ∈ Icc (curves j).lo (curves j).hi, (curves j).path t 0 = t) ∧
      (∀ j, (curves j).image ⊆ V) ∧
      (∀ s, s ∉ H → ∀ x ∈ firstFiber V s, ∃ j, s ∈ Icc (curves j).lo (curves j).hi ∧
        (curves j).path s ∈ connectedComponentIn (firstFiber V s) x) ∧
      (∀ a b c, c ∈ Icc a b → (H : Set ℝ) ∩ Icc a b ⊆ {c} →
        ∀ x ∈ firstBand V a b,
          (connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c}).Nonempty ∧
          ∀ z ∈ connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c},
            connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c} =
              connectedComponentIn (firstFiber V c) z)

/-- Roadmaps in `ℝ^n` given as finite sets of arcs: at most `N` arcs per input point (plus one), of
degree at most `D`, for every bounded zero set of a polynomial of degree at most `d`. -/
def RoadmapFinset (n d N D : ℕ) : Prop :=
  ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d → Bornology.IsBounded (algebraicZeroSet p) →
    ∀ A : Finset (EuclideanSpace ℝ (Fin n)), (A : Set (EuclideanSpace ℝ (Fin n))) ⊆
      algebraicZeroSet p →
    ∃ R : Finset (CoordinateArc n D), R.card ≤ (A.card + 1) * N ∧
      (∀ γ ∈ R, γ.image ⊆ algebraicZeroSet p) ∧
      (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ γ ∈ R, γ.image ∧
      ∀ x ∈ algebraicZeroSet p,
        IsConnected (connectedComponentIn (algebraicZeroSet p) x ∩ ⋃ γ ∈ R, γ.image)

/-- The counting inequality of the induction step. -/
theorem step_count_le {a a' m B N Dc N' : ℕ} (hB : 2 ≤ B) (hN : 1 ≤ N) (hm : m ≤ B) (ha : a' ≤ a)
    (hDc : Dc ≤ a + 3 * B + 1) (hN' : 6 * N * B ^ 2 ≤ N') :
    m + (N * a' + Dc * (m + 1) * N) ≤ (a + 1) * N' := by
  have h1 : Dc * (m + 1) * N ≤ (a + 3 * B + 1) * (B + 1) * N := by gcongr
  have h2 : m ≤ B * N := hm.trans (Nat.le_mul_of_pos_right B hN)
  have h3 : N * a' ≤ N * a := Nat.mul_le_mul_left N ha
  have e1 : a * (B + 2) ≤ a * (6 * B ^ 2) := Nat.mul_le_mul_left a (by nlinarith)
  have e2 : 3 * B ^ 2 + 5 * B + 1 ≤ 6 * B ^ 2 := by nlinarith
  have hin : B + a + (a + 3 * B + 1) * (B + 1) ≤ (a + 1) * (6 * B ^ 2) := by nlinarith
  have hin' : (B + a + (a + 3 * B + 1) * (B + 1)) * N ≤ (a + 1) * (6 * B ^ 2) * N :=
    Nat.mul_le_mul_right N hin
  have hfin : (a + 1) * (6 * B ^ 2) * N ≤ (a + 1) * N' := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith

/-- The induction step (Proposition 15.7). -/
theorem roadmapFinset_succ {c0 k d N D D' N' : ℕ} (hCS : CurveSegmentsWith c0)
    (hIH : RoadmapFinset k d N D) (hN : 1 ≤ N) (hDD : D ≤ D')
    (hBD : roadmapPathBound (k + 1) d c0 ≤ D') (h1 : 1 ≤ D')
    (hN' : 6 * N * roadmapPathBound (k + 1) d c0 ^ 2 ≤ N') :
    RoadmapFinset (k + 1) d N' D' := by
  classical
  intro p hp hbdd A hA
  obtain ⟨H, m, curves, hHcard, hm, -, -, hfirst, hin, hCS1, hband⟩ := hCS k d p hp hbdd
  -- the input points of the slice over `v`
  let Ain : ℝ → Finset (EuclideanSpace ℝ (Fin k)) := fun v =>
    (A.filter (fun y => y 0 = v)).image sphereProjection ∪
      (Finset.univ.filter (fun j => v ∈ Icc (curves j).lo (curves j).hi)).image
        (fun j => sphereProjection ((curves j).path v))
  have hAin : ∀ v, (Ain v : Set (EuclideanSpace ℝ (Fin k))) ⊆ algebraicZeroSet (specPoly v p) := by
    intro v z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨hyA, hy0⟩ := Finset.mem_filter.1 hy
      rw [← sliceLift_mem_algebraicZeroSet, sliceLift_sphereProjection hy0]
      exact hA hyA
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      have hj := (Finset.mem_filter.1 hj).2
      rw [← sliceLift_mem_algebraicZeroSet, sliceLift_sphereProjection (hfirst j v hj)]
      exact hin j ⟨v, hj, rfl⟩
  choose Rs hRcard hRin hRA hRconn using fun v =>
    hIH (specPoly v p) ((totalDegree_specPoly_le v p).trans hp) (isBounded_specPoly hbdd) (Ain v)
      (hAin v)
  let Dist : Finset ℝ := insert 0 (H ∪ A.image (fun y => y 0) ∪
    Finset.univ.image (fun j => (curves j).lo) ∪ Finset.univ.image (fun j => (curves j).hi))
  let Rfin : Finset (CoordinateArc (k + 1) D') :=
    Finset.univ.image (fun j => (curves j).weaken hBD) ∪
      Dist.biUnion (fun v => (Rs v).image (liftArc v hDD h1))
  let Ms : ℝ → Set (EuclideanSpace ℝ (Fin (k + 1))) := fun v => ⋃ γ ∈ Rs v, sliceLift v '' γ.image
  have hM : (⋃ γ ∈ Rfin, γ.image) = roadmapSet Dist (fun j => (curves j).lo)
      (fun j => (curves j).hi) (fun j => (curves j).path) Ms := by
    ext y
    constructor
    · intro h
      obtain ⟨γ, hγ, hy⟩ := mem_iUnion₂.1 h
      rcases Finset.mem_union.1 hγ with hγ | hγ
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hγ
        exact Or.inl (mem_iUnion.2 ⟨j, hy⟩)
      · obtain ⟨v, hv, hγv⟩ := Finset.mem_biUnion.1 hγ
        obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.1 hγv
        rw [image_liftArc] at hy
        exact Or.inr (mem_iUnion₂.2 ⟨v, hv, mem_iUnion₂.2 ⟨γ', hγ', hy⟩⟩)
    · rintro (h | h)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact mem_iUnion₂.2 ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_univ j)),
          hj⟩
      · obtain ⟨v, hv, h'⟩ := mem_iUnion₂.1 h
        obtain ⟨γ, hγ, hy⟩ := mem_iUnion₂.1 h'
        refine mem_iUnion₂.2 ⟨liftArc v hDD h1 γ, Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_image_of_mem _ hγ⟩), ?_⟩
        rw [image_liftArc]
        exact hy
  have hMs : ∀ w, Ms w ⊆ {y | y 0 = w} := by
    intro w y hy
    obtain ⟨γ, -, z, -, rfl⟩ := mem_iUnion₂.1 hy
    exact sliceLift_zero w z
  have hMsV : ∀ v, Ms v ⊆ algebraicZeroSet p := by
    intro v y hy
    obtain ⟨γ, hγ, z, hz, rfl⟩ := mem_iUnion₂.1 hy
    exact sliceLift_mem_algebraicZeroSet.2 (hRin v γ hγ hz)
  have hMsimage : ∀ v, Ms v = sliceLift v '' ⋃ γ ∈ Rs v, γ.image := fun v =>
    (image_iUnion₂ _ _).symm
  have hMV : roadmapSet Dist (fun j => (curves j).lo) (fun j => (curves j).hi)
      (fun j => (curves j).path) Ms ⊆ algebraicZeroSet p :=
    union_subset (iUnion_subset fun j => hin j) (iUnion₂_subset fun v _ => hMsV v)
  have hinput : ∀ {v : ℝ} {y : EuclideanSpace ℝ (Fin (k + 1))}, y 0 = v →
      sphereProjection y ∈ Ain v → y ∈ Ms v := by
    intro v y hy0 hy
    obtain ⟨γ, hγ, hγy⟩ := mem_iUnion₂.1 (hRA v hy)
    exact mem_iUnion₂.2 ⟨γ, hγ, sliceLift_sphereProjection hy0 ▸ mem_image_of_mem _ hγy⟩
  -- the card estimate
  have hDist : Dist.card ≤ A.card + 3 * roadmapPathBound (k + 1) d c0 + 1 := by
    have h1 : Dist.card ≤ (H ∪ A.image (fun y => y 0) ∪ Finset.univ.image (fun j => (curves j).lo) ∪
        Finset.univ.image (fun j => (curves j).hi)).card + 1 := Finset.card_insert_le _ _
    have h2 := Finset.card_union_le (H ∪ A.image (fun y => y 0) ∪
      Finset.univ.image (fun j => (curves j).lo)) (Finset.univ.image (fun j => (curves j).hi))
    have h3 := Finset.card_union_le (H ∪ A.image (fun y => y 0))
      (Finset.univ.image (fun j => (curves j).lo))
    have h4 := Finset.card_union_le H (A.image (fun y => y 0))
    have h5 := Finset.card_image_le (s := A) (f := fun y => y 0)
    have h6 := Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := fun j => (curves
      j).lo)
    have h7 := Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := fun j => (curves
      j).hi)
    simp only [Finset.card_univ, Fintype.card_fin] at h6 h7
    omega
  have hAinc : ∀ v, (Ain v).card ≤ (A.filter (fun y => y 0 = v)).card + m := by
    intro v
    refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le ?_)
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp
  have hcard : Rfin.card ≤ (A.card + 1) * N' := by
    refine (Finset.card_union_le _ _).trans ?_
    have hc1 : (Finset.univ.image (fun j => (curves j).weaken hBD)).card ≤ m := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
        (f := fun j => (curves j).weaken hBD)
    have hc2 : (Dist.biUnion (fun v => (Rs v).image (liftArc v hDD h1))).card ≤
        ∑ v ∈ Dist, ((A.filter (fun y => y 0 = v)).card + m + 1) * N := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => ?_)
      refine Finset.card_image_le.trans ((hRcard v).trans ?_)
      exact Nat.mul_le_mul_right N (by have := hAinc v; omega)
    have hsum : ∑ v ∈ Dist, ((A.filter (fun y => y 0 = v)).card + m + 1) * N =
        N * ∑ v ∈ Dist, (A.filter (fun y => y 0 = v)).card + Dist.card * (m + 1) * N := by
      rw [Finset.mul_sum, Finset.card_eq_sum_ones Dist, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    have hfib : ∑ v ∈ Dist, (A.filter (fun y => y 0 = v)).card ≤ A.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      exact Finset.card_filter_le _ _
    have hB2 : 2 ≤ roadmapPathBound (k + 1) d c0 := by
      unfold roadmapPathBound
      calc 2 = 2 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num)
          (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by positivity)))
    have := step_count_le hB2 hN hm hfib hDist hN'
    rw [hsum] at hc2
    omega
  refine ⟨Rfin, hcard, fun γ hγ y hy => hMV (hM ▸ mem_iUnion₂.2 ⟨γ, hγ, hy⟩), ?_, ?_⟩
  · intro y hyA
    rw [hM]
    have hyD : y 0 ∈ Dist := by
      simp only [Dist, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl (Or.inl (Or.inr ⟨y, hyA, rfl⟩)))
    refine Or.inr (mem_iUnion₂.2 ⟨y 0, hyD, hinput rfl ?_⟩)
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hyA, rfl⟩))
  · intro x hx
    rw [hM]
    obtain ⟨r, hr⟩ := hbdd.subset_closedBall 0
    have hsum0 : 0 ≤ ∑ v ∈ Dist, |v| := Finset.sum_nonneg fun v _ => abs_nonneg v
    refine roadmapSet_trace_isConnected (isClosed_algebraicZeroSet p)
      (R := |r| + 1 + ∑ v ∈ Dist, |v|) ?_ (H := H) ?_ ⟨0, Finset.mem_insert_self _ _⟩ ?_ _ _ _
      (fun j => (curves j).continuousOn) hfirst hin ?_ ?_ hCS1 hband Ms hMs ?_
      (fun v => (Rs v).image (fun γ => sliceLift v (γ.path γ.lo))) ?_ ?_ hx
    · intro y hy
      have hy' := hr hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy'
      have := PiLp.norm_apply_le y 0
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self r]
    · intro h hh
      simp only [Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (Or.inl (Or.inl hh)))
    · intro v hv
      have := Finset.single_le_sum (f := fun v => |v|) (fun v _ => abs_nonneg v) hv
      linarith [abs_nonneg r]
    · intro j
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl (Or.inr ⟨j, Finset.mem_univ _, rfl⟩))
    · intro j
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr ⟨j, Finset.mem_univ _, rfl⟩)
    · intro v _ z hz
      rw [firstFiber_eq_image] at hz ⊢
      obtain ⟨z', hz', rfl⟩ := hz
      rw [← image_connectedComponentIn_sliceLift v hz', hMsimage,
        ← image_inter (sliceLift_injective v)]
      exact (hRconn v z' hz').image _ (continuous_sliceLift v).continuousOn
    · intro v _ z hz
      rw [firstFiber_eq_image] at hz ⊢
      obtain ⟨z', hz', rfl⟩ := hz
      obtain ⟨w, hwC, hwM⟩ := (hRconn v z' hz').nonempty
      obtain ⟨γ, hγ, hwγ⟩ := mem_iUnion₂.1 hwM
      have hsub : γ.image ⊆ connectedComponentIn (algebraicZeroSet (specPoly v p)) z' :=
        subset_connectedComponentIn_of_meets (isPreconnected_Icc.image _ γ.continuousOn)
          (hRin v γ hγ) ⟨w, hwγ, hwC⟩
      refine ⟨sliceLift v (γ.path γ.lo), Finset.mem_image_of_mem _ hγ, ?_⟩
      rw [← image_connectedComponentIn_sliceLift v hz']
      exact mem_image_of_mem _ (hsub ⟨γ.lo, left_mem_Icc.2 γ.le, rfl⟩)
    · intro j v _ hj
      refine hinput (hfirst j v hj) (Finset.mem_union_right _ ?_)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)

end RealAlgebraicSets.RoadmapProof
