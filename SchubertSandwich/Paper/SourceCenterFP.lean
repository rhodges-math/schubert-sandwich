import SchubertSandwich.Paper.SourceCenterCoefficients
import SchubertSandwich.Paper.InputStreamFP
import SchubertSandwich.Paper.ParameterFP
import SchubertSandwich.Paper.BitSampling
import SchubertSandwich.Encodings.FixedFieldFP

/-!
# Binary source-center coefficient computation

The common witness fields supply the odd center numerators. Every scalar query uses
the sole parsed-stream integer producer, including total queries at malformed inputs.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming DyadicEvaluation

private theorem cubeCenterInputNumerator_wordFn {N P W : List Bool → ℕ}
    {X : List Bool → List Bool} (hN : UnaryFn N) (hP : UnaryFn P) (hW : UnaryFn W)
    (hX : X ∈ FP) (hwidth : ∀ z, P z ≤ W z) :
    WordFn (fun y => W (pairFst y)) fun y =>
      cubeCenterInputNumerator (N (pairFst y)) (P (pairFst y))
        (fixedFields (P (pairFst y)) (coordinateDimension (N (pairFst y))) (X (pairFst y)))
        (pairSnd y).length := by
  have hd := coordinateDimension_unary hN
  have hp := fixedFieldCenterNumerator_wordFn (hP.comp pairFst_mem_FP)
    (hW.comp pairFst_mem_FP) UnaryFn.idx (mem_FP_comp pairFst_mem_FP hX)
    (fun y => hwidth (pairFst y))
  have htest := FPPred.lt UnaryFn.idx (hd.comp pairFst_mem_FP)
  apply (WordFn.ite htest hp (WordFn.const (hW.comp pairFst_mem_FP) 1)).of_eq
  intro y
  unfold cubeCenterInputNumerator
  split_ifs <;> rfl

/-- Every natural scalar query is computed in polynomial time from the raw source bits. -/
theorem cubeCenterEntryNumerator_wordFn (imag third : Bool)
    {P W C I J : List Bool → ℕ} {Z X : List Bool → List Bool}
    (hP : UnaryFn P) (hW : UnaryFn W) (hC : UnaryFn C) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hsource : ∀ z, P z ≤ W z)
    (hwidth : ∀ z, inputStreamTotalWidth third (Z z)
      (cubeEvaluationPrecision (inputDimension (Z z)) (P z)) (P z + 1) ≤ W z) :
    WordFn W fun z => cubeCenterEntryNumerator imag third (Z z) (P z)
      (fixedFields (P z) (coordinateDimension (inputDimension (Z z))) (X z))
      (C z) (I z) (J z) := by
  have hn := inputDimension_unary hZ
  have hd := coordinateDimension_unary hn
  have ha := (((UnaryFn.const 3).mul hP).add hd).add (UnaryFn.const 4)
  have hoffset : UnaryFn fun z => if imag then inputDimension (Z z) else 0 := by
    cases imag
    · exact UnaryFn.const 0
    · exact hn
  have hrow := hoffset.add (inputRhoRow_unary hZ hI)
  have hreal := (UnaryFn.const 2).mul hn
  have hq : UnaryFn fun z => natJetIndex (2 * inputDimension (Z z)) (C z)
      ((if imag then inputDimension (Z z) else 0) + inputRhoRow (Z z) (I z)) (J z) :=
    (((hC.mul hreal).add hrow).mul hreal).add hJ
  have hp := cubeCenterInputNumerator_wordFn hn hP hW hX hsource
  have ht : WordFn (fun y => W (pairFst y)) fun y =>
      ((2 ^ (P (pairFst y) + 1) : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (fixedFieldCenterDenominator_wordFn (hP.comp pairFst_mem_FP) (hW.comp pairFst_mem_FP))
  exact inputStreamNumerator_total_wordFn third ha hW hd hq hZ hp ht
    (fun z q => ⟨cubeCenterInputNumerator_bound _ _ _ q, le_rfl⟩) hwidth

/-- The witness predicates query the general center evaluator at the selected mesh. -/
theorem sourceCenterEntryNumerator_wordFn (imag third : Bool)
    {S W C I J : List Bool → ℕ} {Z X : List Bool → List Bool}
    (hS : UnaryFn S) (hW : UnaryFn W) (hC : UnaryFn C) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hsource : ∀ z, sourcePrecision (inputDimension (Z z)) (S z) ≤ W z)
    (hwidth : ∀ z, inputStreamTotalWidth third (Z z)
      (evaluationPrecision (inputDimension (Z z)) (S z))
      (sourcePrecision (inputDimension (Z z)) (S z) + 1) ≤ W z) :
    WordFn W fun z => sourceCenterEntryNumerator imag third (Z z) (S z)
      (sourceIndexOfBits (inputDimension (Z z)) (S z) (X z)) (C z) (I z) (J z) :=
  cubeCenterEntryNumerator_wordFn imag third
    (sourcePrecision_unary (inputDimension_unary hZ) hS) hW hC hI hJ hZ hX hsource hwidth

/-- Center scalar magnitudes are bounded even at malformed raw inputs. -/
theorem cubeCenterEntryNumerator_abs_le (imag third : Bool) (z : List Bool) (p : ℕ)
    (index : CubeIndex (inputDimension z) p) (component i j : ℕ) :
    |cubeCenterEntryNumerator imag third z p index component i j| ≤
      (2 : ℤ) ^ rotationProductWidth (cubeEvaluationPrecision (inputDimension z) p)
        (p + 1) (inputDimension z)
        (factorStreamLength third z) :=
  inputStreamNumerator_abs_le third z _ _ _ _ _ _
    (fun q => ⟨cubeCenterInputNumerator_bound _ _ _ q, le_rfl⟩)

/-- Scalar numerator magnitudes are bounded at the selected witness mesh. -/
theorem sourceCenterEntryNumerator_abs_le (imag third : Bool) (z : List Bool) (s : ℕ)
    (index : SourceIndex (inputDimension z) s) (component i j : ℕ) :
    |sourceCenterEntryNumerator imag third z s index component i j| ≤
      (2 : ℤ) ^ rotationProductWidth (evaluationPrecision (inputDimension z) s)
        (sourcePrecision (inputDimension z) s + 1) (inputDimension z)
        (factorStreamLength third z) :=
  cubeCenterEntryNumerator_abs_le imag third z (sourcePrecision (inputDimension z) s)
    index component i j

end Sandwich
