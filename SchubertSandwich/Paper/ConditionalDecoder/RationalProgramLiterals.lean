import SchubertSandwich.Paper.ConditionalRationalProgramGate
import SchubertSandwich.Paper.ConditionalRationalProgramInputs

/-! # Retain the exact rational literals when building the real chart program -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets

/-- Each code retains the rational number emitted at a constant gate. -/
structure RationalProgramLiterals {ι : Type*} (p : TargetRationalProgram ι) where
  /-- The binary numerator and denominator are taken from this rational. -/
  literal : Fin p.size → ℚ
  /-- The retained rational decodes to the constant in the analytic interpretation. -/
  correct : ∀ i r, p.gate i = .constant r → r = (literal i : ℝ)

/-- Renaming wires does not change constant gate indices or values. -/
def RationalProgramLiterals.renameVariables {ι κ : Type*} {p : TargetRationalProgram ι}
    (code : RationalProgramLiterals p) (relabel : ι → κ) :
    RationalProgramLiterals (p.renameVariables relabel) where
  literal := code.literal
  correct i r h := by
    change mapArithmeticGate (Sum.map relabel id) (p.gate i) = .constant r at h
    cases hg : p.gate i <;> simp only [hg, mapArithmeticGate, ArithmeticGate.constant.injEq,
      reduceCtorEq] at h
    subst r
    exact code.correct i _ hg

/-- Composition retains the concatenation of the two original literal tables. -/
def RationalProgramLiterals.append {ι : Type*} {p : TargetRationalProgram ι}
    {q : TargetRationalProgram (ι ⊕ Fin p.size)}
    (first : RationalProgramLiterals p) (second : RationalProgramLiterals q) :
    RationalProgramLiterals (p.append q) where
  literal := Fin.addCases first.literal second.literal
  correct := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j r h
      have hgate : (p.append q).gate (p.firstGate q j) = p.gate j := by
        unfold TargetRationalProgram.append
        simp only [Fin.addCases_left]
      rw [hgate] at h
      rw [Fin.addCases_left]
      exact first.correct j r h
    · intro j r h
      unfold TargetRationalProgram.append at h
      simp only [Fin.addCases_right] at h
      change mapArithmeticGate _ (q.gate j) = .constant r at h
      rw [Fin.addCases_right]
      cases hg : q.gate j <;> simp only [hg, mapArithmeticGate, ArithmeticGate.constant.injEq,
        reduceCtorEq] at h
      subst r
      exact second.correct j _ hg

/-- A single newly emitted gate preserves the old rationals and its own chosen literal. -/
def RationalProgramLiterals.push {ι : Type*} {p : TargetRationalProgram ι}
    (code : RationalProgramLiterals p) (gate : ArithmeticGate (ι ⊕ Fin p.size)) (literal : ℚ)
    (sound : ∀ r, gate = .constant r → r = (literal : ℝ)) :
    RationalProgramLiterals (p.push gate) := by
  unfold TargetRationalProgram.push
  apply code.append
  refine ⟨fun _ => literal, ?_⟩
  intro i r h
  change mapArithmeticGate Sum.inl gate = .constant r at h
  cases hg : gate <;> simp only [hg, mapArithmeticGate, ArithmeticGate.constant.injEq,
    reduceCtorEq] at h
  subst r
  exact sound _ hg

end Sandwich

