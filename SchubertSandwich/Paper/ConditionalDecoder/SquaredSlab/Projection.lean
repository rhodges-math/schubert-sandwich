import SchubertSandwich.Paper.ConditionalBox.SlabIntervals
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.Tolerance
import SchubertSandwich.Paper.ConditionalDecoder.SlabUnscaledProjection

/-! # The arithmetic chart equations describe the admissible interval union -/

noncomputable section

namespace Sandwich

open MvPolynomial Set RealAlgebraicSets

local notation "d[" n "]" => 2 * (n * n)

private theorem squaredTolerance_rows {n : ℕ} (c : TargetChart n)
    [DecidableEq c.Free] (b L : ℕ) (f : (c.Free → ℝ) → Fin d[n] → ℝ)
    (x : c.Free → ℝ) (η : Fin d[n] → ℝ) :
    (∀ j, chartNormalEntry f x η j ^ 2 ≤
        squaredSlabTolerance c.face.isNone b d[n] L) ↔
      match c.face with
      | none => ∀ j, |chartNormalEntry f x η j| ≤
          Real.sqrt (↑(d[n] : ℕ) : ℝ) * encodedTargetRadius b d[n] L
      | some _ => ∀ j, chartNormalEntry f x η j = 0 := by
  cases hc : c.face with
  | none =>
    simp only [Option.isNone_none]
    exact forall_congr' fun j => squaredSlabTolerance_full b _ L _
  | some e =>
    simp only [Option.isNone_some]
    exact forall_congr' fun j => squaredSlabTolerance_face b _ L _

/-- The signed chart equations and the exact derivative tests describe the projection. -/
theorem squaredSlab_mem_projection {n : ℕ} (c : TargetChart n) [DecidableEq c.Free]
    (p : TargetRationalProgram c.Free) (lo : c.Free → ℤ) (hlo : Icc (fun j => (lo j : ℝ)) 1 =
      c.domain) (f : (c.Free → ℝ) → Fin d[n] → ℝ)
    (box : TargetSlab d[n]) (hb : box.Valid) (out : Fin d[n] → Fin p.size)
    (Dout : Fin d[n] → c.Free → Fin p.size) (b L : ℕ) {bits : ℕ}
    (hv : p.Valid (Icc (fun j => (lo j : ℝ)) 1) bits)
    (hrep : TargetSlabProgramRep p (fun j => lo j) f out Dout) (y : ℝ) :
    let τ := encodedTargetRadius b d[n] L
    y ∈ box.admissibleProjection c f τ ↔
      ∃ (i : Fin d[n]) (negative : Bool) (z : TargetSlabWires (d := d[n]) p → ℝ),
        z ∈ weakZeroSet (targetSlabEquations p box out i negative)
          (targetSlabWeak p (fun j => lo j) box Dout τ) ∧
        (∀ j, eval z (targetSlabRow p Dout j) ^ 2 ≤
          squaredSlabTolerance c.face.isNone b d[n] L) ∧
        y = targetSlabRawOutput p box out τ z := by
  intro τ
  have hτ : 0 ≤ τ := by unfold τ encodedTargetRadius targetRadix; positivity
  rw [box.mem_admissibleProjection hb c f hτ]
  have hrow (z : TargetSlabWires (d := d[n]) p → ℝ)
      (hx : (fun j => z (.inl (.inl j))) ∈ Icc (fun j => (lo j : ℝ)) 1)
      (hg : ∀ i, z (.inr i) = p.eval (fun j => z (.inl (.inl j))) i) (j : c.Free) :
      eval z (targetSlabRow p Dout j) = chartNormalEntry f
        (fun j => z (.inl (.inl j))) (fun i => z (.inl (.inr (.inl i)))) j := by
    rw [← aeval_eq_eval, aeval_targetSlabRow, chartNormalEntry]
    simp only [hg, (hrep _ hx).2]
  have houtput (z : TargetSlabWires (d := d[n]) p → ℝ)
      (hx : (fun j => z (.inl (.inl j))) ∈ Icc (fun j => (lo j : ℝ)) 1)
      (hg : ∀ i, z (.inr i) = p.eval (fun j => z (.inl (.inl j))) i) :
      targetSlabRawOutput p box out τ z = f (fun j => z (.inl (.inl j))) box.pivot +
        τ * z (.inl (.inr (.inr box.pivot))) := by
    simp only [targetSlabRawOutput, hg, (hrep _ hx).1]
  constructor
  · rintro ⟨x, hx, η, hη, hM, u, hu, hI, hy⟩
    have hn := hη.chartNormal c hτ
    obtain ⟨i, hi⟩ := hn.2.1
    let s : TargetSlabOriginal c.Free d[n] → ℝ := Sum.elim x (Sum.elim η u)
    let negative := decide (η i < 0)
    have hs : η i = targetNormalSign negative := by
      by_cases h : η i < 0
      · rw [abs_of_neg h] at hi
        simp [negative, targetNormalSign, h]
        linarith
      · rw [abs_of_nonneg (le_of_not_gt h)] at hi
        simpa [negative, targetNormalSign, h] using hi
    have hS : s ∈ TargetSlabSignedDomain box (Icc (fun j => (lo j : ℝ)) 1) f τ i negative :=
      ⟨hlo.symm ▸ hx, hn, hs, hM, hu, hI⟩
    let z := p.valuation Sum.inl s
    have hz := targetSlab_valuation_mem p (fun j => lo j) f box out Dout τ i negative hv hrep hb hS
    have hx' : (fun j => z (.inl (.inl j))) ∈ Icc (fun j => (lo j : ℝ)) 1 := hlo.symm ▸ hx
    have hg (k : Fin p.size) : z (.inr k) = p.eval (fun j => z (.inl (.inl j))) k := rfl
    refine ⟨i, negative, z, hz, ?_, hy.trans (houtput z hx' hg).symm⟩
    simp_rw [hrow z hx' hg]
    exact (squaredTolerance_rows c b L f x η).mpr hη.2
  · rintro ⟨i, negative, z, hz, hrows, hy⟩
    obtain ⟨⟨hx, hnormal, _, hM, hu, hI⟩, hg⟩ :=
      targetSlab_read_solution p (fun j => lo j) f box out Dout τ i negative hv hrep hb hz
    let x : c.Free → ℝ := fun j => z (.inl (.inl j))
    let η : Fin d[n] → ℝ := fun i => z (.inl (.inr (.inl i)))
    have hx' : x ∈ Icc (fun j => (lo j : ℝ)) 1 := hx
    simp_rw [hrow z hx' hg] at hrows
    have hη : c.AdmissibleNormal f x τ η :=
      ⟨(targetNormal_norm_eq_one_iff η).mpr ⟨hnormal.1, hnormal.2.1⟩,
        (squaredTolerance_rows c b L f x η).mp hrows⟩
    exact ⟨x, hlo ▸ hx', η, hη, hM, fun i => z (.inl (.inr (.inr i))),
      hu, hI, hy.trans (houtput z hx' hg)⟩

end Sandwich
