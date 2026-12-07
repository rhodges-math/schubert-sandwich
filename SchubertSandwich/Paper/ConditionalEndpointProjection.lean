import SchubertSandwich.Paper.ConditionalEndpointFormula
import SchubertSandwich.Paper.ConditionalEndpointAtomTests
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.Semantics

/-! # The elimination formula represents the endpoint projection -/

namespace Sandwich

open MvPolynomial PolynomialSystems RealAlgebraicSets Set

variable {ι : Type*} {f d L : ℕ} (p : TargetRationalProgram ι) (free : ι ≃ Fin f)

local notation "W" => EndpointSlabWires p d
local notation "A" => TargetSlabAtomLabel p d

private theorem endpointFormula_realConditions (literals : Fin p.size → ℚ)
    (hl : ∀ i r, p.gate i = .constant r → r = literals i)
    (lo : ι → ℤ) (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size)
    (pivot : Fin d) (full : Bool) (b start : ℕ) (hs : start ≤ L) (table : Fin L → Bool)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (y : ℝ) :
    let box := targetPrefixSlab b start table m pivot
    let τ := encodedTargetRadius b d L
    (endpointEliminationFormula p free literals lo out Dout pivot full b start table m).holds y ↔
      ∃ (i : Fin d) (negative : Bool) (z : TargetSlabWires (d := d) p → ℝ),
        z ∈ weakZeroSet (targetSlabEquations p box out i negative)
          (targetSlabWeak p (fun j => lo j) box Dout τ) ∧
        (∀ j, eval z (targetSlabRow p Dout j) ^ 2 ≤ squaredSlabTolerance full b d L) ∧
        y = targetSlabRawOutput p box out τ z := by
  intro box τ
  rw [endpointEliminationFormula_holds]
  have hconst (z : W → ℝ) (c : EndpointSlabConstant d) :=
    c.equation_iff (b := b) (fun a => .inr (.inr (.inl a))) hs table m pivot z
  let test (z : W → ℝ) (hc : ∀ c, z (.inr (.inr (.inl c))) = c.value box τ) :=
    endpointSlabAtom_test p literals hl lo out Dout box τ full z hc
  constructor
  · rintro ⟨z, hfree, hcoeffs, hshared, ⟨i, negative⟩, hsigns⟩
    let chart := z ∘ Sum.inl
    have hc (c : EndpointSlabConstant d) := (hconst z c).mp (hcoeffs c)
    have link (j : ι) : z (.inr (.inl j)) = eval chart (targetSlabRow p Dout j) :=
      (test z hc (.inr (.inl (.inr (.inl (j, false)))))).mp
        (hshared (.inl (.inr (.inl (j, false)))))
    have rows (j : ι) : eval chart (targetSlabRow p Dout j) ^ 2 ≤
        squaredSlabTolerance full b d L := by
      rw [← link j]
      have h := (test z hc (.inr (.inl (.inr (.inl (j, true)))))).mp
        (hshared (.inl (.inr (.inl (j, true)))))
      cases full <;> exact h
    have output : z (.inr (.inr (.inr ()))) = targetSlabRawOutput p box out τ chart :=
      (test z hc (.inr (.inr ()))).mp (hshared (.inr ()))
    refine ⟨i, negative, chart, ⟨fun j => (test z hc (.inl ((i, negative), j))).mp (hsigns j), ?_⟩,
      rows, hfree.symm.trans output⟩
    rintro (⟨j, upper⟩ | (⟨j, upper⟩ | ⟨q, side⟩))
    · exact (test z hc (.inr (.inl (.inl (j, upper))))).mp (hshared (.inl (.inl (j, upper))))
    · have hj := squaredSlabTolerance_le_coarse full b d L (rows j)
      rw [← aeval_eq_eval] at hj
      cases upper
      · simp only [targetSlabWeak, Bool.false_eq_true, ite_false, map_add, aeval_C,
          Algebra.algebraMap_self_apply]
        linarith [(abs_le.mp hj).1]
      · simp only [targetSlabWeak, ite_true, map_sub, aeval_C, Algebra.algebraMap_self_apply]
        exact sub_nonneg.mpr (abs_le.mp hj).2
    · exact (test z hc (.inr (.inl (.inr (.inr (q, side)))))).mp
        (hshared (.inl (.inr (.inr (q, side)))))
  · rintro ⟨i, negative, chart, hChart, rows, hfree⟩
    let row j := eval chart (targetSlabRow p Dout j)
    let z : W → ℝ := Sum.elim chart (Sum.elim row (Sum.elim (EndpointSlabConstant.value box τ)
      (fun _ => y)))
    have hc (c : EndpointSlabConstant d) : z (.inr (.inr (.inl c))) = c.value box τ := rfl
    refine ⟨z, rfl, fun c => (hconst z c).mpr (hc c), ?_, ⟨i, negative⟩, fun j => ?_⟩
    · rintro ((⟨j, upper⟩ | (⟨j, upper⟩ | ⟨q, side⟩)) | ⟨⟩)
      · exact (test z hc (.inr (.inl (.inl (j, upper))))).mpr (hChart.2 (.inl (j, upper)))
      · cases upper
        · exact (test z hc (.inr (.inl (.inr (.inl (j, false)))))).mpr rfl
        · apply (test z hc (.inr (.inl (.inr (.inl (j, true)))))).mpr
          have h := rows j
          cases full <;> exact h
      · exact (test z hc (.inr (.inl (.inr (.inr (q, side)))))).mpr
          (hChart.2 (.inr (.inr (q, side))))
      · exact (test z hc (.inr (.inr ()))).mpr hfree
    · exact (test z hc (.inl ((i, negative), j))).mpr (hChart.1 j)

/-- The integer existential query holds exactly on the projected union (6.15). -/
theorem endpointEliminationFormula_projection {n f L : ℕ} (chart : TargetChart n)
    [DecidableEq chart.Free] (p : TargetRationalProgram chart.Free) (free : chart.Free ≃ Fin f)
    (literals : Fin p.size → ℚ) (hl : ∀ i r, p.gate i = .constant r → r = literals i)
    (lo : chart.Free → ℤ) (hlo : Icc (fun j => (lo j : ℝ)) 1 = chart.domain)
    (g : (chart.Free → ℝ) → Fin (2 * (n * n)) → ℝ)
    (out : Fin (2 * (n * n)) → Fin p.size) (Dout : Fin (2 * (n * n)) → chart.Free → Fin p.size)
    (b start : ℕ) (hs : start ≤ L) (table : Fin L → Bool)
    (m : Fin (2 * (n * n)) → Fin (targetRadiusExponent (2 * (n * n)) L + 1))
    (pivot : Fin (2 * (n * n))) (hb : (targetPrefixSlab b start table m pivot).Valid) {bits : ℕ}
    (hv : p.Valid (Icc (fun j => (lo j : ℝ)) 1) bits)
    (hrep : TargetSlabProgramRep p (fun j => lo j) g out Dout) (y : ℝ) :
    (endpointEliminationFormula p free literals lo out Dout pivot chart.face.isNone b start table m
      ).holds y ↔
      y ∈ (targetPrefixSlab b start table m pivot).admissibleProjection chart g
        (encodedTargetRadius b (2 * (n * n)) L) :=
  (endpointFormula_realConditions p free literals hl lo out Dout pivot chart.face.isNone
    b start hs table m y).trans
      (squaredSlab_mem_projection chart p lo hlo g _ hb out Dout b L hv hrep y).symm

end Sandwich
