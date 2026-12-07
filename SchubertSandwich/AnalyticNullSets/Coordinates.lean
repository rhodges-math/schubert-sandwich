import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Separating a real coordinate

Prepending a real coordinate is analytic and preserves product Lebesgue measure.
These identities allow dimension induction on finite real coordinate spaces.
-/

namespace AnalyticNullSets

open MeasureTheory

/-- Prepending the second component to the first component is an analytic coordinate map. -/
theorem analyticAt_cons {n : ℕ} (p : (Fin n → ℝ) × ℝ) :
    AnalyticAt ℝ (fun q : (Fin n → ℝ) × ℝ =>
      (Fin.cons q.2 q.1 : Fin (n + 1) → ℝ)) p := by
  apply AnalyticAt.pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using
      (analyticAt_snd : AnalyticAt ℝ (fun q : (Fin n → ℝ) × ℝ => q.2) p)
  · simpa only [Fin.cons_succ, Function.comp_def, ContinuousLinearMap.proj_apply] using
      ((ContinuousLinearMap.proj (R := ℝ) j).analyticAt _).comp
        (analyticAt_fst : AnalyticAt ℝ (fun q : (Fin n → ℝ) × ℝ => q.1) p)

/-- Prepending a coordinate preserves Lebesgue measure. -/
theorem measurePreserving_cons (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × ℝ =>
      (Fin.cons p.2 p.1 : Fin (n + 1) → ℝ)) := by
  have hm : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _
  have hs : MeasurePreserving
      (Prod.swap : ((Fin n → ℝ) × ℝ) → ℝ × (Fin n → ℝ)) :=
    Measure.measurePreserving_swap
  have hcomp := hm.comp hs
  change MeasurePreserving (fun p : (Fin n → ℝ) × ℝ =>
    Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) 0 p.2 p.1) volume volume at hcomp
  simpa only [Fin.insertNth_zero'] using hcomp

end AnalyticNullSets
