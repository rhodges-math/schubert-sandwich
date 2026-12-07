import Mathlib.Topology.Connected.Clopen
import SchubertSandwich.RealAlgebraicSets.Roadmaps.ActiveConstraintField
import SchubertSandwich.RealAlgebraicSets.Roadmaps.ControlledFlow

/-! # Invariance and unit-speed transport on a regular band

Good times form a clopen set in the allowed time interval. The enlarged
band ensures that the controlled derivatives can be used in a neighborhood
of each good time, including times at the boundary of the basic set.
-/

namespace RealAlgebraicSets

open Set Filter Metric

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [Fintype J]

/-- The basic set specified by equalities and weak inequalities. -/
def basicClosedSet (p : I → E → ℝ) (q : J → E → ℝ) : Set E :=
  {x | (∀ i, p i x = 0) ∧ ∀ j, 0 ≤ q j x}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I] [Fintype J] in
/-- Continuous equalities and weak inequalities define a closed set. -/
theorem isClosed_basicClosedSet {p : I → E → ℝ} {q : J → E → ℝ}
    (hp : ∀ i, Continuous (p i)) (hq : ∀ j, Continuous (q j)) : IsClosed (basicClosedSet p q) := by
  have heq : basicClosedSet p q = (⋂ i, (p i) ⁻¹' {(0 : ℝ)}) ∩ (⋂ j, (q j) ⁻¹' Ici 0) := by
    ext x
    simp [basicClosedSet]
  rw [heq]
  exact (isClosed_iInter fun i => isClosed_singleton.preimage (hp i)).inter
    (isClosed_iInter fun j => isClosed_Ici.preimage (hq j))

private theorem const_speed_eq {f : ℝ → ℝ} {a b s : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hs : ∀ u ∈ Ioo a b, HasDerivAt f s u) :
    f b = f a + s * (b - a) := by
  obtain ⟨u, hu, heq⟩ := exists_hasDerivAt_eq_slope f (fun _ => s) hab hf hs
  have h := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp heq
  linarith

omit [FiniteDimensional ℝ E] [Fintype I] [Fintype J] in
private theorem controlled_segment {p : I → E → ℝ} {q : J → E → ℝ} {G : E → ℝ}
    {γ : ℝ → E} {v : E → E} {a b : ℝ} (hab : a < b)
    (hp : ∀ i, Differentiable ℝ (p i)) (hq : ∀ j, Differentiable ℝ (q j))
    (hG : Differentiable ℝ G) (hγ : ContinuousOn γ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (v (γ t)) t)
    (hctrl : ∀ t ∈ Ioo a b, v (γ t) ∈ ControlledLevelDirections p q G (γ t)) :
    (γ a ∈ basicClosedSet p q ↔ γ b ∈ basicClosedSet p q) ∧ G (γ b) = G (γ a) + (b - a) := by
  have hgD (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (G ∘ γ) 1 t := by
    simpa [(hctrl t ht).1] using (hG (γ t)).hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
  have hpD (i : I) (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (p i ∘ γ) 0 t := by
    simpa [(hctrl t ht).2.1 i] using (hp i (γ t)).hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
  have hqD (j : J) (t : ℝ) (ht : t ∈ Ioo a b) (hj : q j (γ t) < 0) :
      HasDerivAt (q j ∘ γ) 0 t := by
    simpa [(hctrl t ht).2.2 j hj.le] using (hq j (γ t)).hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
  have hpeq (i : I) : p i (γ a) = p i (γ b) := by
    simpa [Function.comp_def] using (const_speed_eq hab
      ((hp i).continuous.comp_continuousOn hγ) (hpD i)).symm
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨haP, haQ⟩
      exact ⟨fun i => (hpeq i).symm.trans (haP i), fun j =>
        nonneg_of_hasDerivAt_zero_on_negative hab.le ((hq j).continuous.comp_continuousOn hγ)
          (haQ j) (hqD j)⟩
    · rintro ⟨hbP, hbQ⟩
      exact ⟨fun i => (hpeq i).trans (hbP i), fun j =>
        nonneg_of_reverse_deriv_zero hab.le
          ((hq j).continuous.comp_continuousOn hγ) (hbQ j) (hqD j)⟩
  · simpa [Function.comp_def] using const_speed_eq hab (hG.continuous.comp_continuousOn hγ) hgD

omit [FiniteDimensional ℝ E] [Fintype I] [Fintype J] in
/-- A trajectory issued from a point of the band stays in the band for
every time consistent with the predicted unit-speed level. -/
theorem controlledLevelFlow_invariant {p : I → E → ℝ} {q : J → E → ℝ} {G : E → ℝ}
    {γ : ℝ → E} {v : E → E} {a b l u : ℝ} {W : Set E}
    (hp : ∀ i, Differentiable ℝ (p i)) (hq : ∀ j, Differentiable ℝ (q j))
    (hG : Differentiable ℝ G) (hW : IsOpen W)
    (hband : basicClosedSet p q ∩ G ⁻¹' Icc l u ⊆ W)
    (hctrl : ∀ y ∈ W, v y ∈ ControlledLevelDirections p q G y)
    (hγ : ContinuousOn γ (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (v (γ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hstart : γ t₀ ∈ basicClosedSet p q)
    (hlevels : ∀ t ∈ Icc a b, G (γ t₀) + (t - t₀) ∈ Icc l u) :
    ∀ t ∈ Icc a b, γ t ∈ basicClosedSet p q ∧ G (γ t) = G (γ t₀) + (t - t₀) := by
  let A := Icc a b
  let Z : Set A := {t | γ t ∈ basicClosedSet p q ∧ G (γ t) = G (γ t₀) + (t - t₀)}
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hcont : Continuous (fun t : A => γ t) := continuousOn_iff_continuous_domRestrict.mp hγ
  have hzclosed : IsClosed Z := by
    refine (isClosed_basicClosedSet (fun i => (hp i).continuous) (fun j =>
      (hq j).continuous)).preimage
      hcont |>.inter (isClosed_eq (hG.continuous.comp hcont) ?_)
    fun_prop
  have hzopen : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hlev : G (γ t) ∈ Icc l u := by
      rw [ht.2]
      exact hlevels t t.property
    have ht' : γ t ∈ W := hband ⟨ht.1, hlev⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hcont.continuousAt (hW.mem_nhds ht'))
    apply Metric.mem_nhds_iff.mpr
    refine ⟨ε, hε, ?_⟩
    intro t' ht'
    have hdist : |(t' : ℝ) - t| < ε := by
      change dist (t' : ℝ) (t : ℝ) < ε at ht'
      rwa [Real.dist_eq] at ht'
    have hstay {r s : ℝ} (hrs : r ≤ s)
        (hends : (r = t ∧ s = t') ∨ (r = t' ∧ s = t)) (w : ℝ) (hw : w ∈ Icc r s) : γ w ∈ W := by
      have hwA : w ∈ A := by
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t.property.1.trans hw.1, hw.2.trans t'.property.2⟩
        · exact ⟨t'.property.1.trans hw.1, hw.2.trans t.property.2⟩
      apply hball (a := ⟨w, hwA⟩)
      change dist w (t : ℝ) < ε
      rw [Real.dist_eq]
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hw.1)]
        exact (sub_le_sub_right hw.2 _).trans_lt (le_abs_self _ |>.trans_lt hdist)
      · rw [abs_of_nonpos (sub_nonpos.mpr hw.2)]
        exact (neg_le_neg (sub_le_sub_right hw.1 _)).trans_lt (neg_le_abs _ |>.trans_lt hdist)
    rcases lt_trichotomy (t : ℝ) (t' : ℝ) with h | h | h
    · have hsub : Icc (t : ℝ) t' ⊆ A := Icc_subset_Icc t.property.1 t'.property.2
      obtain ⟨heq, hg⟩ := controlled_segment h hp hq hG (hγ.mono hsub)
        (fun w hw => hderiv w ⟨t.property.1.trans_lt hw.1, hw.2.trans_le t'.property.2⟩)
        (fun w hw => hctrl _ (hstay h.le (.inl ⟨rfl, rfl⟩) w ⟨hw.1.le, hw.2.le⟩))
      exact ⟨heq.mp ht.1, by linarith [ht.2]⟩
    · exact Subtype.ext h ▸ ht
    · have hsub : Icc (t' : ℝ) t ⊆ A := Icc_subset_Icc t'.property.1 t.property.2
      obtain ⟨heq, hg⟩ := controlled_segment h hp hq hG (hγ.mono hsub)
        (fun w hw => hderiv w ⟨t'.property.1.trans_lt hw.1, hw.2.trans_le t.property.2⟩)
        (fun w hw => hctrl _ (hstay h.le (.inr ⟨rfl, rfl⟩) w ⟨hw.1.le, hw.2.le⟩))
      exact ⟨heq.mpr ht.1, by linarith [ht.2]⟩
  have hzne : Z.Nonempty := ⟨⟨t₀, ht₀⟩, hstart, by simp⟩
  have hz : Z = univ := IsClopen.eq_univ ⟨hzclosed, hzopen⟩ hzne
  intro t ht
  have : (⟨t, ht⟩ : A) ∈ Z := hz.symm ▸ mem_univ _
  exact this

end RealAlgebraicSets
