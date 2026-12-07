import SchubertSandwich.AnalyticNullSets.Coordinates
import SchubertSandwich.AnalyticNullSets.Slices

/-! # Analytic zero sets on boxes

Dimension induction and analytic sections show that a nonzero analytic function on a
closed real coordinate box has a null zero set.
-/

namespace AnalyticNullSets

open Set MeasureTheory

/-- Membership in a coordinate box separates into the tail box and the first interval. -/
theorem cons_mem_Icc {n : ℕ} {a b : Fin (n + 1) → ℝ} {x : Fin n → ℝ} {t : ℝ} :
    Fin.cons t x ∈ Icc a b ↔
      x ∈ Icc (Fin.tail a) (Fin.tail b) ∧ t ∈ Icc (a 0) (b 0) := by
  simp only [Set.mem_Icc, Fin.le_cons, Fin.cons_le]
  constructor
  · rintro ⟨⟨ha₀, ha⟩, hb₀, hb⟩
    exact ⟨⟨ha, hb⟩, ha₀, hb₀⟩
  · rintro ⟨⟨ha, hb⟩, ha₀, hb₀⟩
    exact ⟨⟨ha₀, ha⟩, hb₀, hb⟩

/-- The zero set of an analytic function on a closed coordinate box is measurable. -/
theorem measurableSet_box_zeroSet {n : ℕ} {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc a b)) :
    MeasurableSet {x | x ∈ Icc a b ∧ f x = 0} := by
  have hc := hf.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := (0 : ℝ)))
  exact hc.measurableSet

/-- A nonzero analytic function on a closed coordinate box has a null zero set. -/
theorem volume_zeroSet_Icc (n : ℕ) :
    ∀ {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}, AnalyticOnNhd ℝ f (Icc a b) →
      (∃ x ∈ Icc a b, f x ≠ 0) → volume {x | x ∈ Icc a b ∧ f x = 0} = 0 := by
  induction n with
  | zero =>
      intro f a b _ hnonzero
      obtain ⟨x₀, _, hvalue⟩ := hnonzero
      have hempty : {x | x ∈ Icc a b ∧ f x = 0} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hvalue ((Subsingleton.elim x x₀) ▸ hx.2)
      rw [hempty, measure_empty]
  | succ n ih =>
      intro f a b hf hnonzero
      obtain ⟨x₀, hx₀, hvalue⟩ := hnonzero
      have hxpair : Fin.tail x₀ ∈ Icc (Fin.tail a) (Fin.tail b) ∧
          x₀ 0 ∈ Icc (a 0) (b 0) :=
        cons_mem_Icc.mp (by simpa only [Fin.cons_self_tail] using hx₀)
      have hg : AnalyticOnNhd ℝ
          (fun p : (Fin n → ℝ) × ℝ => f (Fin.cons p.2 p.1))
          (Icc (Fin.tail a) (Fin.tail b) ×ˢ Icc (a 0) (b 0)) := by
        intro p hp
        exact (hf _ (cons_mem_Icc.mpr hp)).comp
          (f := fun q : (Fin n → ℝ) × ℝ => (Fin.cons q.2 q.1 : Fin (n + 1) → ℝ))
          (x := p) (analyticAt_cons p)
      have hslice : AnalyticOnNhd ℝ (fun y => f (Fin.cons (x₀ 0) y))
          (Icc (Fin.tail a) (Fin.tail b)) := by
        intro y hy
        exact (hg (y, x₀ 0) ⟨hy, hxpair.2⟩).comp
          (f := fun z : Fin n → ℝ => (z, x₀ 0)) (x := y)
          (analyticAt_id.prod analyticAt_const)
      have hsection := ih hslice ⟨Fin.tail x₀, hxpair.1, by
        simpa only [Fin.cons_self_tail] using hvalue⟩
      have hproduct := analytic_zeroSet_closed_prod volume hg isClosed_Icc isClosed_Icc
        isPreconnected_Icc hxpair.2 hsection
      have hpre := (measurePreserving_cons n).measure_preimage
        (measurableSet_box_zeroSet hf).nullMeasurableSet
      rw [← hpre]
      have hsets :
          (fun p : (Fin n → ℝ) × ℝ => (Fin.cons p.2 p.1 : Fin (n + 1) → ℝ)) ⁻¹'
            {x | x ∈ Icc a b ∧ f x = 0} =
          {p : (Fin n → ℝ) × ℝ | p.1 ∈ Icc (Fin.tail a) (Fin.tail b) ∧
            p.2 ∈ Icc (a 0) (b 0) ∧ f (Fin.cons p.2 p.1) = 0} := by
        ext p
        change (Fin.cons p.2 p.1 ∈ Icc a b ∧ f (Fin.cons p.2 p.1) = 0) ↔
          p.1 ∈ Icc (Fin.tail a) (Fin.tail b) ∧ p.2 ∈ Icc (a 0) (b 0) ∧
            f (Fin.cons p.2 p.1) = 0
        rw [cons_mem_Icc]
        exact and_assoc
      rw [hsets]
      exact hproduct

end AnalyticNullSets
