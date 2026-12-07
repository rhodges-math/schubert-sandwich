import SchubertSandwich.Paper.ConditionalDecoder.CompiledDerivativeReadback
import SchubertSandwich.Paper.ConditionalTargetLiftRealization

/-! # Interpret a physical chart packet by the original map and its derivatives -/

noncomputable section

namespace Sandwich

open TangentSweep RealAlgebraicSets

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {count d : ℕ}
  (wires : LabelledWires ι (Fin d)) (literals : RationalProgramLiterals wires.program)
  (order : ι ≃ Fin count)

local notation "TS" => buildOrdered literals order wires.program.size le_rfl

/-- The computed derivative rows preserve the semantics of all the published target labels. -/
theorem typedChartGraph_rep (f : (ι → ℝ) → Fin d → ℝ) (lo : ι → ℝ)
    (pointers : Fin d → Fin wires.program.size)
    (hpoint : ∀ i, wires.output i = Sum.inr (pointers i))
    (out : Fin d → Fin (TS).sweep.program.size)
    (Dout : Fin d → ι → Fin (TS).sweep.program.size)
    (ho : ∀ i, out i = (TS).sweep.original (pointers i))
    (hD : ∀ i j, (TS).sweep.derivative (pointers i) j = Sum.inr (Dout i j))
    (hvalid : wires.program.Valid Set.univ 4) (hf : Differentiable ℝ f)
    (heval : ∀ x i, wires.value x i = f x i) :
    TargetSlabProgramRep (TS).sweep.program lo f out Dout := by
  have cor := buildOrdered_correct literals order wires.program.size le_rfl
  have val (x : ι → ℝ) (i : Fin d) : wires.program.eval x (pointers i) = f x i := by
    simpa only [LabelledWires.value, hpoint, Sum.elim_inr] using heval x i
  intro x _
  constructor
  · intro i
    rw [ho, cor.1, val]
  · intro i j
    let project : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hd := project.hasFDerivAt.comp x (hf x).hasFDerivAt
    have he : (fun y => wires.program.eval y (pointers i)) = project ∘ f := funext (fun y =>
      val y i)
    have hw := (wires.program.eval_fderiv hvalid (Set.mem_univ x) (pointers i)).2 (Pi.single j 1)
    have hd' : fderiv ℝ (fun y => wires.program.eval y (pointers i)) x (Pi.single j 1) =
        fderiv ℝ f x (Pi.single j 1) i := by
      rw [he, hd.fderiv]
      rfl
    have hc := cor.2 x (pointers i) j
    rw [hD, Sum.elim_inr] at hc
    have hcast : Fin.castLE (TS).sweep.steps_le (pointers i) = pointers i := Fin.ext rfl
    rw [hcast] at hc
    exact hc.trans (hw.symm.trans hd')

end

/-- The recorded coefficient is the unique rational literal and so retains its validity bound. -/
theorem RationalProgramLiterals.width_of_valid {ι : Type*} {p : TargetRationalProgram ι}
    (lits : RationalProgramLiterals p) {D : Set (ι → ℝ)} {B : ℕ} (valid : p.Valid D B)
    (i : Fin p.size) (r : ℝ) (hi : p.gate i = .constant r) :
    r = (lits.literal i : ℝ) ∧ (lits.literal i).num.natAbs.size + (lits.literal i).den.size
      ≤ B := by
  have h := valid i
  rw [hi] at h
  obtain ⟨q, hq, hbound⟩ := h
  have hval := lits.correct i r hi
  have hsame : q = lits.literal i := Rat.cast_injective (hq.symm.trans hval)
  exact ⟨hval, hsame ▸ hbound⟩

end Sandwich
