import SchubertSandwich.DyadicEvaluation.Rotations.GlobalAngularData

/-!
# Polynomial-time global phase derivative components

Unary equality tests select the unique active derivative direction. The zero and both mixed
second derivative cases use the same signed-word angular numerator producer.
-/

namespace DyadicEvaluation

open RationalRotations Complexity LinearProgramming

/-- A selected global angular derivative component is polynomial-time at any adequate width. -/
theorem globalAngularComponent_wordFn (isSin : Bool) (order : Fin 3)
    {A T W S I J : List Bool → ℕ} {P : List Bool → ℤ}
    (hA : UnaryFn A) (hW : UnaryFn W) (hS : UnaryFn S) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 19) ≤ W z) :
    WordFn W fun z => jetComponent (globalAngularNumeratorJet isSin (P z) (T z)
      (A z) (S z)) order (I z) (J z) := by
  have h := angularNumeratorJet_wordFn isSin hA hW hp ht hwidth
  have hz := WordFn.const hW 0
  fin_cases order
  · exact h.1
  · apply (WordFn.ite (FPPred.eq hI hS) (h.2.1 ()) hz).of_eq
    intro z
    dsimp only [jetComponent, globalAngularNumeratorJet, sparseJet]
    unfold singleDirectionLookup
    split_ifs <;> rfl
  · apply (WordFn.ite ((FPPred.eq hI hS).and (FPPred.eq hJ hS))
      (h.2.2 () ()) hz).of_eq
    intro z
    dsimp only [jetComponent, globalAngularNumeratorJet, sparseJet]
    unfold singleDirectionLookup
    split_ifs <;> simp_all

end DyadicEvaluation
