import SchubertSandwich.DyadicEvaluation.Rotations.EmbeddedPolarBounds
import SchubertSandwich.DyadicEvaluation.Rotations.GlobalPolarFP
import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetWords

/-!
# Uniform polynomial-time embedded polar factor tables

Unary comparisons insert the adjacent local block and its identity complement. The derivative
coordinates and matrix indices vary with the input, including after realification.
-/

namespace DyadicEvaluation

open RationalRotations Complexity LinearProgramming

private theorem local_entry_wordFn {W B I J : List Bool → ℕ}
    {f : List Bool → Fin 2 → Fin 2 → ℤ} (hB : UnaryFn B) (hI : UnaryFn I)
    (hJ : UnaryFn J) (hf : ∀ i j, WordFn W fun z => f z i j) :
    WordFn W fun z => f z (polarLocalIndex (B z) (I z)) (polarLocalIndex (B z) (J z)) := by
  have hrow0 := WordFn.ite (FPPred.eq hJ hB) (hf 0 0) (hf 0 1)
  have hrow1 := WordFn.ite (FPPred.eq hJ hB) (hf 1 0) (hf 1 1)
  apply (WordFn.ite (FPPred.eq hI hB) hrow0 hrow1).of_eq
  intro z
  unfold polarLocalIndex
  split_ifs <;> rfl

/-- Every embedded complex entry derivative is polynomial-time with variable global indices. -/
theorem embeddedPolarComplexComponent_wordFn (imag : Bool) (order : Fin 3)
    {A T Tθ W B R S I J U V : List Bool → ℕ} {P Pθ : List Bool → ℤ}
    (hA : UnaryFn A) (hW : UnaryFn W) (hB : UnaryFn B)
    (hR : UnaryFn R) (hS : UnaryFn S) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hU : UnaryFn U) (hV : UnaryFn V)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (hpθ : WordFn W Pθ) (htθ : WordFn W fun z => (Tθ z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 25) ≤ W z) :
    WordFn W fun z => jetComponent (embeddedPolarComplexNumerator imag (B z) (R z)
      (S z) (P z) (T z) (Pθ z) (Tθ z) (A z) (I z) (J z)) order (U z) (V z) := by
  have hlocal := local_entry_wordFn hB hI hJ (fun i j =>
    globalPolarComponent_wordFn imag order hA hW hR hS hU hV hp ht hpθ htθ hwidth i j)
  have hz := WordFn.const hW 0
  have hden := polarCommonDenominator_wordFn hA hW hp ht htθ
  have hout : WordFn W fun z => jetComponent
      (⟨if imag then 0 else if I z = J z then polarCommonDenominator (P z) (T z)
        (Tθ z) (A z) else 0, fun _ => 0, fun _ _ => 0⟩ : SecondJet ℕ ℤ)
      order (U z) (V z) := by
    fin_cases order
    · cases imag
      · exact WordFn.ite (FPPred.eq hI hJ) hden hz
      · exact hz
    · exact hz
    · exact hz
  have hB1 := hB.add (UnaryFn.const 1)
  have hsupport := ((FPPred.eq hI hB).or (FPPred.eq hI hB1)).and
    ((FPPred.eq hJ hB).or (FPPred.eq hJ hB1))
  apply (WordFn.ite hsupport hlocal hout).of_eq
  intro z
  unfold embeddedPolarComplexNumerator
  split <;> rfl

/-- Every realified factor derivative entry is polynomial-time with variable matrix indices. -/
theorem embeddedPolarRealComponent_wordFn (order : Fin 3)
    {A T Tθ W N B R S I J U V : List Bool → ℕ} {P Pθ : List Bool → ℤ}
    (hA : UnaryFn A) (hW : UnaryFn W) (hN : UnaryFn N) (hB : UnaryFn B)
    (hR : UnaryFn R) (hS : UnaryFn S) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hU : UnaryFn U) (hV : UnaryFn V)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (hpθ : WordFn W Pθ) (htθ : WordFn W fun z => (Tθ z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 25) ≤ W z) :
    WordFn W fun z => jetComponent (embeddedPolarRealNumerator (N z) (B z) (R z)
      (S z) (P z) (T z) (Pθ z) (Tθ z) (A z) (I z) (J z)) order (U z) (V z) := by
  have hre := embeddedPolarComplexComponent_wordFn false order hA hW hB hR hS
    (hI.mod hN) (hJ.mod hN) hU hV hp ht hpθ htθ hwidth
  have him := embeddedPolarComplexComponent_wordFn true order hA hW hB hR hS
    (hI.mod hN) (hJ.mod hN) hU hV hp ht hpθ htθ hwidth
  have hupper := WordFn.ite (FPPred.eq (hI.div hN) (UnaryFn.const 0)) him.neg him
  apply (WordFn.ite (FPPred.eq (hI.div hN) (hJ.div hN)) hre hupper).of_eq
  intro z
  unfold embeddedPolarRealNumerator
  split_ifs <;> simp only [jetComponent_map]

end DyadicEvaluation
