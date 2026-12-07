import SchubertSandwich.DyadicEvaluation.TrigIntegers
import SchubertSandwich.DyadicEvaluation.ArctanFP
import SchubertSandwich.DyadicEvaluation.TrigBounds
import SchubertSandwich.Encodings.RationalWords

/-!
# Polynomial-time integer Taylor numerators

Sine and cosine integer numerators are computed by a unary bounded sum of powers and exact
factorial divisions. The same signed word width is used throughout the computation.
-/

namespace DyadicEvaluation

open Complexity LinearProgramming Encodings

/-- Integer Taylor numerators at variable rational arguments are polynomial-time as signed words. -/
theorem trigNumerator_wordFn (isSin : Bool) {M T W : List Bool → ℕ} {P : List Bool → ℤ}
    (hM : UnaryFn M) (hW : UnaryFn W) (hP : WordFn W P)
    (hT : WordFn W fun z => (T z : ℤ)) (hwidth : ∀ z, arctanWidth (M z) ≤ W z) :
    WordFn W fun z => trigNumerator isSin (P z) (T z) (M z) := by
  have hctx := hM.comp pairFst_mem_FP
  have hWctx := hW.comp pairFst_mem_FP
  have hindex := min_index_unary hM
  have hexp : UnaryFn fun y => 2 * M (pairFst y) + 1 :=
    ((UnaryFn.const 2).mul hctx).add (UnaryFn.const 1)
  have hdegree : UnaryFn fun y =>
      2 * min (pairSnd y).length (M (pairFst y)) + isSin.toNat :=
    ((UnaryFn.const 2).mul hindex).add (UnaryFn.const isSin.toNat)
  have hfac := WordFn.factorial hWctx hexp
  have hdivisor := WordFn.factorial hWctx hdegree
  have hquot := hfac.div_of_dvd hdivisor
    (fun y => (arctan_factorial_fits (M (pairFst y)) le_rfl).mono (hwidth (pairFst y)))
    (fun y => (arctan_factorial_fits (M (pairFst y))
      (trig_degree_le (Nat.min_le_right _ _) isSin)).mono (hwidth (pairFst y)))
    (fun y => by
      exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos
        (2 * min (pairSnd y).length (M (pairFst y)) + isSin.toNat)))
    (fun y => by exact_mod_cast trig_term_factorial_dvd (Nat.min_le_right
      (pairSnd y).length (M (pairFst y))) isSin)
  have hsign := (WordFn.const hWctx (-1)).pow hindex
  have hpowers := (hP.comp pairFst_mem_FP).pow hdegree
  have htpowers := (hT.comp pairFst_mem_FP).pow (hexp.sub hdegree)
  have hterm := ((hsign.mul hpowers).mul htpowers).mul hquot
  have hsum := WordFn.sum hW hM
    (f := fun z i => (-1 : ℤ) ^ min i (M z) * P z ^ (2 * min i (M z) + isSin.toNat) *
      (T z : ℤ) ^ (2 * M z + 1 - (2 * min i (M z) + isSin.toNat)) *
        (((2 * M z + 1).factorial : ℤ) /
          ((2 * min i (M z) + isSin.toNat).factorial : ℤ))) hterm
  exact hsum.of_eq fun z => by
    apply Finset.sum_congr rfl
    intro i hi
    have hmin : min i (M z) = i := Nat.min_eq_left (Nat.le_of_lt (Finset.mem_range.mp hi))
    simp only [hmin, trigNumeratorTerm, Int.natCast_div]

end DyadicEvaluation
