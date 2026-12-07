import SchubertSandwich.DyadicEvaluation.Rotations.PhaseFactorBounds
import SchubertSandwich.DyadicEvaluation.Rotations.GlobalAngularFP
import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetWords

/-!
# Uniform terminal phase entry programs

Each complex diagonal coordinate is selected using unary comparisons. First and second global
directions use the sparse angular program, and realification adds its off-diagonal sign.
-/

namespace DyadicEvaluation

open RationalRotations Complexity LinearProgramming

/-- Every complex phase factor derivative entry is polynomial-time with variable indices. -/
theorem phaseFactorComplexComponent_wordFn (imag : Bool) (order : Fin 3)
    {A T W B S I J U V : List Bool → ℕ} {P : List Bool → ℤ}
    (hA : UnaryFn A) (hW : UnaryFn W) (hB : UnaryFn B) (hS : UnaryFn S)
    (hI : UnaryFn I) (hJ : UnaryFn J) (hU : UnaryFn U) (hV : UnaryFn V)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 19) ≤ W z) :
    WordFn W fun z => jetComponent (phaseFactorComplexNumerator imag (B z) (S z)
      (P z) (T z) (A z) (I z) (J z)) order (U z) (V z) := by
  have hlocal := globalAngularComponent_wordFn imag order hA hW hS hU hV hp ht hwidth
  have hz := WordFn.const hW 0
  have hden := angularDenominator_wordFn hA hW ht
  have hout : WordFn W fun z => jetComponent
      (⟨if imag then 0 else if I z = J z then (angularDenominator (T z) (A z) : ℤ) else 0,
        fun _ => 0, fun _ _ => 0⟩ : SecondJet ℕ ℤ) order (U z) (V z) := by
    fin_cases order
    · cases imag
      · exact WordFn.ite (FPPred.eq hI hJ) hden hz
      · exact hz
    · exact hz
    · exact hz
  have hsupport := (FPPred.eq hI hJ).and (FPPred.eq hI hB)
  apply (WordFn.ite hsupport hlocal hout).of_eq
  intro z
  unfold phaseFactorComplexNumerator
  split <;> rfl

/-- Every realified phase derivative entry is polynomial-time with variable matrix coordinates. -/
theorem phaseFactorRealComponent_wordFn (order : Fin 3)
    {A T W N B S I J U V : List Bool → ℕ} {P : List Bool → ℤ}
    (hA : UnaryFn A) (hW : UnaryFn W) (hN : UnaryFn N) (hB : UnaryFn B) (hS : UnaryFn S)
    (hI : UnaryFn I) (hJ : UnaryFn J) (hU : UnaryFn U) (hV : UnaryFn V)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 19) ≤ W z) :
    WordFn W fun z => jetComponent (phaseFactorRealNumerator (N z) (B z) (S z)
      (P z) (T z) (A z) (I z) (J z)) order (U z) (V z) := by
  have hre := phaseFactorComplexComponent_wordFn false order hA hW hB hS
    (hI.mod hN) (hJ.mod hN) hU hV hp ht hwidth
  have him := phaseFactorComplexComponent_wordFn true order hA hW hB hS
    (hI.mod hN) (hJ.mod hN) hU hV hp ht hwidth
  have hupper := WordFn.ite (FPPred.eq (hI.div hN) (UnaryFn.const 0)) him.neg him
  apply (WordFn.ite (FPPred.eq (hI.div hN) (hJ.div hN)) hre hupper).of_eq
  intro z
  unfold phaseFactorRealNumerator
  split_ifs <;> simp only [jetComponent_map]

end DyadicEvaluation
