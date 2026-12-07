import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Convex.PathConnected
import SchubertSandwich.RealAlgebraicSets.Roadmaps.CompactFieldSelection
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RegularTangentField

/-! # The controlled field for a regular band of a basic set

The target direction changes the level at unit speed. It preserves all
equalities and all inequalities that are active at the center of its local
patch. An inactive inequality remains positive throughout that patch.
-/

namespace RealAlgebraicSets

open Set Filter
open scoped Topology

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [Fintype J]

private abbrev ActiveCoordinate (q : J → E → ℝ) (x : E) :=
  Option (I ⊕ {j : J // q j x = 0})

private def activeCoordinates (p : I → E → ℝ) (q : J → E → ℝ) (G : E → ℝ)
    (x y : E) : ActiveCoordinate (I := I) q x → ℝ
  | none => G y
  | some (.inl i) => p i y
  | some (.inr j) => q j y

/-- The level coordinate and the active constraints have independent differentials. -/
def RegularActiveLevel (p : I → E → ℝ) (q : J → E → ℝ) (G : E → ℝ) (x : E) : Prop := by
  classical
  exact Function.Surjective (fderiv ℝ (activeCoordinates p q G x) x)

omit [FiniteDimensional ℝ E] [Fintype I] [Fintype J] in
/-- Independent active differentials realize every assignment to the
level and the constraint coordinates. Values at inactive inequalities
are immaterial. -/
theorem regularActiveLevel_iff_forall_targets
    (p : I → E → ℝ) (q : J → E → ℝ) (G : E → ℝ) (x : E)
    (hp : ∀ i, DifferentiableAt ℝ (p i) x) (hq : ∀ j, DifferentiableAt ℝ (q j) x)
    (hG : DifferentiableAt ℝ G x) :
    RegularActiveLevel p q G x ↔
      ∀ (t : ℝ) (a : I → ℝ) (b : J → ℝ), ∃ v : E,
        fderiv ℝ G x v = t ∧ (∀ i, fderiv ℝ (p i) x v = a i) ∧
          ∀ j, q j x = 0 → fderiv ℝ (q j) x v = b j := by
  classical
  let H := activeCoordinates p q G x
  have hD : ∀ i : ActiveCoordinate (I := I) q x, DifferentiableAt ℝ (H · i) x := by
    intro i
    cases i with
    | none => exact hG
    | some i => cases i with
      | inl i => exact hp i
      | inr j => exact hq j.val
  have hcomp (v : E) (i : ActiveCoordinate (I := I) q x) :
      fderiv ℝ H x v i = fderiv ℝ (H · i) x v := by rw [fderiv_pi hD]; rfl
  change Function.Surjective (fderiv ℝ H x) ↔ _
  constructor
  · intro hs t a b
    let u : ActiveCoordinate (I := I) q x → ℝ
      | none => t
      | some (.inl i) => a i
      | some (.inr j) => b j.val
    obtain ⟨v, hv⟩ := hs u
    have h (i : ActiveCoordinate (I := I) q x) : fderiv ℝ (H · i) x v = u i :=
      (hcomp v i).symm.trans (congrFun hv i)
    exact ⟨v, h none, fun i => h (some (.inl i)), fun j hj => h (some (.inr ⟨j, hj⟩))⟩
  · intro hs u
    let qTarget (j : J) := if h : q j x = 0 then u (some (.inr ⟨j, h⟩)) else 0
    obtain ⟨v, h₀, h₁, h₂⟩ := hs (u none) (fun i => u (some (.inl i))) qTarget
    refine ⟨v, funext fun i => ?_⟩
    rw [hcomp]
    cases i with
    | none => exact h₀
    | some i => cases i with
      | inl i => exact h₁ i
      | inr j => exact (h₂ j.val j.property).trans (dite_eq_left j.property)

/-- The field is normalized for the level and tangent to the prescribed constraints. -/
def ControlledLevelDirections (p : I → E → ℝ) (q : J → E → ℝ) (G : E → ℝ) (x : E) : Set E :=
  {v | fderiv ℝ G x v = 1 ∧ (∀ i, fderiv ℝ (p i) x v = 0) ∧
    ∀ j, q j x ≤ 0 → fderiv ℝ (q j) x v = 0}

omit [FiniteDimensional ℝ E] [Fintype I] [Fintype J] in
private theorem convex_controlledLevelDirections (p : I → E → ℝ) (q : J → E → ℝ)
    (G : E → ℝ) (x : E) : Convex ℝ (ControlledLevelDirections p q G x) := by
  intro u hu v hv a b _ _ hab
  obtain ⟨hGu, hpu, hqu⟩ := hu
  obtain ⟨hGv, hpv, hqv⟩ := hv
  refine ⟨?_, fun i => ?_, fun j hj => ?_⟩
  · simpa [map_add, map_smul, hGu, hGv] using hab
  · simp [map_add, map_smul, hpu i, hpv i]
  · simp [map_add, map_smul, hqu j hj, hqv j hj]

omit [FiniteDimensional ℝ E] in
private theorem exists_local_controlledLevelDirections {p : I → E → ℝ} {q : J → E → ℝ}
    {G : E → ℝ} (hp : ∀ i, ContDiff ℝ 2 (p i)) (hq : ∀ j, ContDiff ℝ 2 (q j))
    (hG : ContDiff ℝ 2 G) {x : E} (hx : ∀ j, 0 ≤ q j x) (hreg : RegularActiveLevel p q G x) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ v : E → E, ContDiffOn ℝ 1 v U ∧
      ∀ y ∈ U, v y ∈ ControlledLevelDirections p q G y := by
  classical
  let H := activeCoordinates p q G x
  have hc (a : ActiveCoordinate (I := I) q x) : ContDiff ℝ 2 (H · a) := by
    cases a with
    | none => exact hG
    | some a => cases a with | inl i => exact hp i | inr j => exact hq j.val
  have hH : ContDiff ℝ 2 H := contDiff_pi.mpr hc
  let e (a : ActiveCoordinate (I := I) q x) : ℝ := if a = none then 1 else 0
  obtain ⟨U, hU, hxU, v, hv, hdesc⟩ := exists_local_derivative_lift hH x hreg e
  obtain ⟨V, hV, hxV, hinact⟩ := exists_open_inactive_constraints q (fun j => (hq j).continuous) x
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, v, hv.mono inter_subset_left, ?_⟩
  intro y hy
  have h := hdesc y hy.1
  change (fderiv ℝ (fun z a => H z a) y) (v y) = e at h
  rw [fderiv_pi (fun a => (hc a).differentiable (by norm_num) y)] at h
  have hcoordinate (a : ActiveCoordinate (I := I) q x) :
      fderiv ℝ (H · a) y (v y) = e a := congrFun h a
  refine ⟨by simpa [e, H, activeCoordinates] using hcoordinate none, fun i => ?_, fun j hj => ?_⟩
  · simpa [e, H, activeCoordinates] using hcoordinate (some (.inl i))
  · have hjx : q j x = 0 := le_antisymm
      (le_of_not_gt fun hp => not_lt_of_ge hj (hinact y hy.2 j hp)) (hx j)
    simpa [e, H, activeCoordinates] using hcoordinate (some (.inr ⟨j, hjx⟩))

/-- A compact regular band admits a smooth, globally Lipschitz controlled
field on an open neighborhood of the band. -/
theorem exists_compact_controlledLevelField {p : I → E → ℝ} {q : J → E → ℝ}
    {G : E → ℝ} (hp : ∀ i, ContDiff ℝ 2 (p i)) (hq : ∀ j, ContDiff ℝ 2 (q j))
    (hG : ContDiff ℝ 2 G) {K : Set E} (hK : IsCompact K)
    (hineq : ∀ x ∈ K, ∀ j, 0 ≤ q j x) (hreg : ∀ x ∈ K, RegularActiveLevel p q G x) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ ∃ v : E → E,
      ContDiff ℝ 1 v ∧ HasCompactSupport v ∧ (∃ C, LipschitzWith C v) ∧
        ∀ y ∈ W, v y ∈ ControlledLevelDirections p q G y := by
  classical
  have hlocal (x : K) := exists_local_controlledLevelDirections hp hq hG
    (hineq x x.property) (hreg x x.property)
  choose U hU hcover v hv ht using hlocal
  let O : Set E := ⋃ x : K, U x
  have hKO : K ⊆ O := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hcover ⟨x, hx⟩⟩
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open (isOpen_iUnion hU) hKO
  let S := Metric.cthickening r K
  let T := ControlledLevelDirections p q G
  obtain ⟨V, hV, hVs, hVl, hVm⟩ := exists_compact_lipschitz_selection hK.cthickening T
    (fun z _ => convex_controlledLevelDirections p q G z) (fun y hy => by
      obtain ⟨x, hyx⟩ := mem_iUnion.mp (hsub hy)
      exact ⟨U x, hU x, hyx, v x, hv x, fun z hz => ht x z hz.1⟩)
  refine ⟨Metric.thickening r K, Metric.isOpen_thickening, Metric.self_subset_thickening hr K,
    V, hV, hVs, hVl, fun y hy => hVm y ((Metric.thickening_subset_cthickening r K) hy)⟩

omit [FiniteDimensional ℝ E] in
/-- At a regular active level, there is a feasible path of descent
which stays in the sublevel through its initial point. -/
theorem exists_regular_descending_sublevel_path {p : I → E → ℝ} {q : J → E → ℝ}
    {G : E → ℝ} (hp : ∀ i, ContDiff ℝ 1 (p i)) (hq : ∀ j, ContDiff ℝ 1 (q j))
    (hG : ContDiff ℝ 1 G) {x : E} (hxP : ∀ i, p i x = 0) (hxQ : ∀ j, 0 ≤ q j x)
    (hreg : RegularActiveLevel p q G x) (W : Set E) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ y : E, G y < G x ∧ JoinedIn
      {z ∈ W | (∀ i, p i z = 0) ∧ (∀ j, 0 ≤ q j z) ∧ G z ≤ G x} x y := by
  classical
  let H := activeCoordinates p q G x
  have hHC (a : ActiveCoordinate (I := I) q x) : ContDiff ℝ 1 (H · a) := by
    cases a with
    | none => exact hG
    | some a => cases a with | inl i => exact hp i | inr j => exact hq j.val
  have hH : ContDiff ℝ 1 H := contDiff_pi.mpr hHC
  obtain ⟨V, hV, hxV, r, hr, hrx, hsection⟩ :=
    exists_local_section_of_surj_deriv hH x hreg
  obtain ⟨W₀, hW₀, hxW₀, hinactive⟩ := exists_open_inactive_constraints q (fun j =>
    (hq j).continuous) x
  let e (a : ActiveCoordinate (I := I) q x) : ℝ := if a = none then 1 else 0
  let line (s : ℝ) := H x + s • e
  have hline : Continuous line := by dsimp [line]; fun_prop
  have hline0 : line 0 = H x := by simp [line]
  have hVL : ∀ᶠ s in 𝓝 (0 : ℝ), line s ∈ V :=
    hline.continuousAt.eventually (hV.mem_nhds (hline0.symm ▸ hxV))
  have hrl : ContinuousAt r (line 0) :=
    hr.continuousAt (hV.mem_nhds (hline0.symm ▸ hxV))
  have hWL : ∀ᶠ s in 𝓝 (0 : ℝ), r (line s) ∈ W₀ ∩ W := by
    have hbase : r (line 0) ∈ W₀ ∩ W := by
      rw [hline0, hrx]
      exact ⟨hxW₀, hxW⟩
    exact (hrl.tendsto.comp hline.continuousAt.tendsto).eventually ((hW₀.inter hW).mem_nhds hbase)
  obtain ⟨ε, hε, hnear⟩ := Metric.mem_nhds_iff.mp (hVL.and hWL)
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have ht (s : ℝ) (hs : s ∈ Icc (-δ) 0) : line s ∈ V ∧ r (line s) ∈ W₀ ∩ W := by
    apply hnear
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hs.2]
    exact (by linarith [hs.1] : -s ≤ δ).trans_lt (half_lt_self hε)
  have hcoords (s : ℝ) (hs : s ∈ Icc (-δ) 0) :
      (∀ i, p i (r (line s)) = 0) ∧ (∀ j, 0 ≤ q j (r (line s))) ∧
        G (r (line s)) = G x + s := by
    have hEq := hsection (line s) (ht s hs).1
    have hvals (a : ActiveCoordinate (I := I) q x) :
        H (r (line s)) a = H x a + s * e a := congrFun hEq a
    refine ⟨fun i => ?_, fun j => ?_, ?_⟩
    · simpa [H, activeCoordinates, e, hxP i] using hvals (some (.inl i))
    · by_cases hj : q j x = 0
      · have heq : q j (r (line s)) = 0 := by
          simpa [H, activeCoordinates, e, hj] using hvals (some (.inr ⟨j, hj⟩))
        exact heq.ge
      · exact (hinactive _ (ht s hs).2.1 j (lt_of_le_of_ne (hxQ j) (Ne.symm hj))).le
    · simpa [H, activeCoordinates, e] using hvals none
  let y := r (line (-δ))
  have hy : G y < G x := by
    change G (r (line (-δ))) < G x
    rw [(hcoords (-δ) ⟨le_rfl, neg_nonpos.mpr hδ.le⟩).2.2]
    linarith
  have hf (t : unitInterval) : (t : ℝ) * (-δ) ∈ Icc (-δ) 0 := by
    exact ⟨by
      simpa only [one_mul] using mul_le_mul_of_nonpos_right t.property.2 (neg_nonpos.mpr hδ.le),
      mul_nonpos_of_nonneg_of_nonpos t.property.1 (neg_nonpos.mpr hδ.le)⟩
  refine ⟨y, hy, ⟨{
    toFun := fun t => r (line ((t : ℝ) * (-δ)))
    continuous_toFun := hr.comp_continuous (hline.comp (by fun_prop)) (fun t => (ht _ (hf t)).1)
    source' := by simp [hline0, hrx]
    target' := by simp [y]
  }, fun t => ?_⟩⟩
  have h := hcoords _ (hf t)
  exact ⟨(ht _ (hf t)).2.2, h.1, h.2.1,
    h.2.2.trans_le (add_le_of_nonpos_right (hf t).2)⟩

/-- Near a regular point, the strict sublevel of a basic set is nonempty
and path connected. The active-coordinate chart gives an intersection of
a ball with linear equalities and halfspaces. -/
theorem exists_pathConnected_strictSublevel {p : I → E → ℝ} {q : J → E → ℝ}
    {G : E → ℝ} (hp : ∀ i, ContDiff ℝ 1 (p i)) (hq : ∀ j, ContDiff ℝ 1 (q j))
    (hG : ContDiff ℝ 1 G) {x : E} (hxP : ∀ i, p i x = 0) (hxQ : ∀ j, 0 ≤ q j x)
    (hreg : RegularActiveLevel p q G x) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ IsPathConnected
      {y ∈ U | (∀ i, p i y = 0) ∧ (∀ j, 0 ≤ q j y) ∧ G y < G x} := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let H := activeCoordinates p q G x
  let F := ActiveCoordinate (I := I) q x → ℝ
  have hHC (a : ActiveCoordinate (I := I) q x) : ContDiff ℝ 1 (H · a) := by
    cases a with
    | none => exact hG
    | some a => cases a with | inl i => exact hp i | inr j => exact hq j.val
  have hH : ContDiff ℝ 1 H := contDiff_pi.mpr hHC
  let D := fderiv ℝ H x
  have hD : D.range = ⊤ := LinearMap.range_eq_top.mpr hreg
  let hAt : ContDiffAt ℝ 1 H x := hH.contDiffAt
  let hs := hAt.hasStrictFDerivAt (by norm_num)
  let e := hs.implicitToOpenPartialHomeomorph H D hD
  have he (y : E) : (e y).1 = H y := hs.implicitToOpenPartialHomeomorph_fst hD y
  have hxS : x ∈ e.source := hs.mem_implicitToOpenPartialHomeomorph_source hD
  have hCen : e x = (H x, (0 : D.ker)) := hs.implicitToOpenPartialHomeomorph_self hD
  obtain ⟨W, hW, hxW, hinactive⟩ := exists_open_inactive_constraints q (fun j =>
    (hq j).continuous) x
  let V := e.target ∩ e.symm ⁻¹' W
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hW
  have hxV : e x ∈ V := ⟨e.map_source hxS, by rwa [mem_preimage, e.left_inv hxS]⟩
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hxV)
  let Ball := Metric.ball (e x) r
  let U := e.source ∩ e ⁻¹' Ball
  let C : Set (F × D.ker) :=
    {v | (∀ i, v.1 (some (.inl i)) = 0) ∧ (∀ j : {j : J // q j x = 0}, 0 ≤ v.1 (some (.inr j))) ∧
      v.1 none < G x}
  have hconvC : Convex ℝ C := by
    intro u hu v hv a b ha hb hab
    refine ⟨fun i => ?_, fun j => ?_, ?_⟩
    · change a * u.1 (some (.inl i)) + b * v.1 (some (.inl i)) = 0
      rw [hu.1 i, hv.1 i, mul_zero, mul_zero, add_zero]
    · exact add_nonneg (mul_nonneg ha (hu.2.1 j)) (mul_nonneg hb (hv.2.1 j))
    · change a * u.1 none + b * v.1 none < G x
      calc
        _ < a * G x + b * G x := by
          by_cases h : 0 < a
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu.2.2 h)
              (mul_le_mul_of_nonneg_left hv.2.2.le hb)
          · have h' : 0 < b := by linarith
            exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu.2.2.le ha)
              (mul_lt_mul_of_pos_left hv.2.2 h')
        _ = G x := by rw [← add_mul, hab, one_mul]
  let basis (i : ActiveCoordinate (I := I) q x) : ℝ := if i = none then 1 else 0
  let line (u : ℝ) : F × D.ker := (H x - u • basis, 0)
  have hline : Continuous line := by dsimp [line]; fun_prop
  have hline0 : line 0 = e x := by simp [line, hCen]
  have h0Ball : line 0 ∈ Ball := by
    rw [hline0]
    exact Metric.mem_ball_self hr
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp
    (hline.continuousAt.eventually (Metric.isOpen_ball.mem_nhds h0Ball))
  have hpoint : line (δ / 2) ∈ Ball ∩ C := by
    refine ⟨hsmall ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    · refine ⟨fun i => ?_, fun j => ?_, ?_⟩
      · simp [line, H, basis, activeCoordinates, hxP i]
      · simp [line, H, basis, activeCoordinates, j.property]
      · simpa [line, H, basis, activeCoordinates] using half_pos hδ
  have himage : e.symm '' (Ball ∩ C) =
      {y ∈ U | (∀ i, p i y = 0) ∧ (∀ j, 0 ≤ q j y) ∧ G y < G x} := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvV := hrV hv.1
      have hback := e.right_inv hvV.1
      have hcoords : H (e.symm v) = v.1 := (he _).symm.trans (congrArg Prod.fst hback)
      have hvU : e.symm v ∈ U := by
        refine ⟨e.map_target hvV.1, ?_⟩
        change e (e.symm v) ∈ Ball
        rw [hback]
        exact hv.1
      refine ⟨hvU, fun i => ?_, fun j => ?_, ?_⟩
      · exact (congrFun hcoords (some (.inl i))).trans (hv.2.1 i)
      · by_cases hj : q j x = 0
        · change 0 ≤ H (e.symm v) (some (.inr ⟨j, hj⟩))
          rw [hcoords]
          exact hv.2.2.1 ⟨j, hj⟩
        · exact (hinactive _ hvV.2 j (lt_of_le_of_ne (hxQ j) (Ne.symm hj))).le
      · change H (e.symm v) none < G x
        rw [hcoords]
        exact hv.2.2.2
    · rintro ⟨hy, hP, hQ, hG⟩
      refine ⟨e y, ⟨hy.2, ?_⟩, e.left_inv hy.1⟩
      unfold C
      rw [mem_ofPred_eq, he]
      exact ⟨hP, fun j => hQ j.val, hG⟩
  refine ⟨U, e.isOpen_inter_preimage Metric.isOpen_ball, ⟨hxS, Metric.mem_ball_self hr⟩, ?_⟩
  rw [← himage]
  have ht : Ball ∩ C ⊆ e.target := fun _ h => (hrV h.1).1
  exact (((convex_ball _ _).inter hconvC).isPathConnected ⟨_, hpoint⟩).image'
    (e.continuousOn_symm.mono ht)

end RealAlgebraicSets
