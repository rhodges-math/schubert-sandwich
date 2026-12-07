import SchubertSandwich.Encodings.IntegerQueries
import SchubertSandwich.Paper.DyadicNormalizationFP
import SchubertSandwich.Paper.InputStreamFP
import SchubertSandwich.Paper.ParameterFP

/-!
# Integer programs at arbitrary encoded dyadic source points

Numerators are read from the ordinary signed integer-list encoding. The radial prefix
is preserved; angular numerators use the sole exact periodic normalization. Every component
of a framed value, Jacobian or Hessian is selected from the same concrete product evaluator.
-/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence Complexity LinearProgramming DyadicEvaluation

attribute [local irreducible] inputDimension inputWordLength inputWordLabel inputOccurrenceCount
  tailWord tailOccurrenceOffset factorStreamLength firstWordQuery streamIsPhase streamIsAdjoint
  streamActive streamRadial streamAngular

/-- The input itself determines the scalar budget, including its dyadic exponent. -/
def dyadicPointBitBudget (exponent : ℕ) (point : List Bool) : ℕ := max exponent point.length

/-- The scalar input budget is computed in polynomial time without a provided size witness. -/
theorem dyadicPointBitBudget_unary {E : List Bool → ℕ} {Point : List Bool → List Bool}
    (hE : UnaryFn E) (hPoint : Point ∈ FP) :
    UnaryFn fun z => dyadicPointBitBudget (E z) (Point z) := hE.max (UnaryFn.length hPoint)

/-- An arbitrary encoded dyadic source numerator, normalized only in angular positions. -/
def dyadicPointInputNumerator (z : List Bool) (exponent L : ℕ) (point : List Bool) (k : ℕ) : ℤ :=
  dyadicNormalizeInteger (k < inputOccurrenceCount z) exponent
    (boundedIntegerListEntry L k point)

/-- The framed matrix scalar at a general encoded dyadic source point. -/
def dyadicPointEntryNumerator (imag third : Bool) (z : List Bool)
    (exponent a L : ℕ) (point : List Bool) (component i j : ℕ) : ℤ :=
  inputStreamNumerator third z (coordinateDimension (inputDimension z))
    (natJetIndex (2 * inputDimension z) component
      ((if imag then inputDimension z else 0) + inputRhoRow z i) j) a
    (dyadicPointInputNumerator z exponent L point) (fun _ => 2 ^ exponent)

/-- Fitting finite input lists are read as the sole exact periodic numerator normalization. -/
theorem dyadicPointInputNumerator_encode {d : ℕ} (z : List Bool) (exponent L : ℕ)
    (p : Fin d → ℤ) (hp : ∀ i, (p i).natAbs < 2 ^ L) (i : Fin d) :
    dyadicPointInputNumerator z exponent L (DataEncode.bitstringEncode (List.ofFn p)) i.val =
      dyadicNormalizeNumerator (inputOccurrenceCount z) exponent p i := by
  have hread : boundedIntegerListEntry L i.val
      (DataEncode.bitstringEncode (List.ofFn p)) = p i := by
    rw [boundedIntegerListEntry_encode]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        dite_eq_left i.isLt, Option.getD_some]
    · intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact hp j
  unfold dyadicPointInputNumerator
  rw [hread]
  rfl

/-- The computed input budget exactly recovers every encoded finite dyadic numerator. -/
theorem dyadicPointInputNumerator_encode_budget {d : ℕ} (z : List Bool) (exponent : ℕ)
    (p : Fin d → ℤ) (i : Fin d) :
    dyadicPointInputNumerator z exponent
      (dyadicPointBitBudget exponent (DataEncode.bitstringEncode (List.ofFn p)))
      (DataEncode.bitstringEncode (List.ofFn p)) i.val =
        dyadicNormalizeNumerator (inputOccurrenceCount z) exponent p i := by
  apply dyadicPointInputNumerator_encode
  intro j
  exact (natAbs_lt_two_pow_integer_list_length (List.ofFn p) (p j)
    (List.mem_ofFn.mpr ⟨j, rfl⟩)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_max_right _ _))

/-- Every normalized input query meets the declared binary magnitude budget. -/
theorem dyadicPointInputNumerator_abs_le (z : List Bool) (exponent L : ℕ)
    (point : List Bool) (k : ℕ) (hexponent : exponent ≤ L) :
    |dyadicPointInputNumerator z exponent L point k| ≤ (2 : ℤ) ^ L := by
  unfold dyadicPointInputNumerator dyadicNormalizeInteger
  split_ifs
  · exact (boundedIntegerValue_abs_lt _ _).le
  · rw [abs_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact (Int.emod_lt_of_pos _ (by positivity : (0 : ℤ) < 2 ^ exponent)).le.trans
      (pow_le_pow_right₀ (by norm_num) hexponent)

/-- Every natural normalized input query is computed directly in polynomial time. -/
theorem dyadicPointInputNumerator_wordFn
    {Z Point : List Bool → List Bool} {E L W I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hPoint : Point ∈ FP) (hE : UnaryFn E) (hL : UnaryFn L)
    (hW : UnaryFn W) (hI : UnaryFn I) (hexponent : ∀ z, E z ≤ L z)
    (hwidth : ∀ z, L z + 2 ≤ W z) :
    WordFn W fun z => dyadicPointInputNumerator (Z z) (E z) (L z) (Point z) (I z) := by
  have hp := boundedIntegerListEntry_wordFn hL hW hI hPoint (fun z => by
    have h := hwidth z
    omega)
  apply dyadicNormalizeInteger_wordFn (FPPred.lt hI (inputOccurrenceCount_unary hZ)) hE hW hp
  · intro z
    exact boundedIntegerValue_fits _ _ _ (hwidth z)
  · intro z
    have h := hwidth z
    have he := hexponent z
    omega

/-- A common width covers general scalar evaluation, fitting input words and decoded outputs. -/
def dyadicPointWorkingWidth (third : Bool) (z : List Bool) (a L : ℕ) : ℕ :=
  inputStreamTotalWidth third z a L +
    rotationProductWidth a L (inputDimension z) (factorStreamLength third z) + L + a + 8

/-- The common general-dyadic working width is polynomial-time in unary. -/
theorem dyadicPointWorkingWidth_unary (third : Bool)
    {Z : List Bool → List Bool} {A L : List Bool → ℕ}
    (hZ : Z ∈ FP) (hA : UnaryFn A) (hL : UnaryFn L) :
    UnaryFn fun z => dyadicPointWorkingWidth third (Z z) (A z) (L z) :=
  ((((inputStreamTotalWidth_unary third hA hL hZ).add
    (rotationProductWidth_unary hA hL (inputDimension_unary hZ)
      (factorStreamLength_unary third hZ))).add hL).add hA).add (UnaryFn.const 8)

/-- General encoded dyadic value and both derivative arrays have polynomial-time words. -/
theorem dyadicPointEntryNumerator_wordFn (imag third : Bool)
    {Z Point : List Bool → List Bool} {E A L W C I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hPoint : Point ∈ FP) (hE : UnaryFn E) (hA : UnaryFn A)
    (hL : UnaryFn L) (hW : UnaryFn W) (hC : UnaryFn C) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hexponent : ∀ z, E z ≤ L z)
    (hwidth : ∀ z, dyadicPointWorkingWidth third (Z z) (A z) (L z) ≤ W z) :
    WordFn W fun z => dyadicPointEntryNumerator imag third (Z z) (E z) (A z) (L z)
      (Point z) (C z) (I z) (J z) := by
  unfold dyadicPointEntryNumerator
  have hn := inputDimension_unary hZ
  have hreal := (UnaryFn.const 2).mul hn
  have hoffset : UnaryFn fun z => if imag then inputDimension (Z z) else 0 := by
    cases imag
    · exact UnaryFn.const 0
    · exact hn
  have hq := (((hC.mul hreal).add (hoffset.add (inputRhoRow_unary hZ hI))).mul hreal).add hJ
  have hinput : ∀ z, L z + 2 ≤ W z := fun z => by
    have h := hwidth z
    dsimp only [dyadicPointWorkingWidth] at h
    omega
  have hp := dyadicPointInputNumerator_wordFn (mem_FP_comp pairFst_mem_FP hZ)
    (mem_FP_comp pairFst_mem_FP hPoint) (hE.comp pairFst_mem_FP) (hL.comp pairFst_mem_FP)
    (hW.comp pairFst_mem_FP) UnaryFn.idx (fun y => hexponent (pairFst y))
    (fun y => hinput (pairFst y))
  have ht : WordFn (fun y => W (pairFst y)) fun y => ((2 ^ E (pairFst y) : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (WordFn.const (hW.comp pairFst_mem_FP) 2).pow (hE.comp pairFst_mem_FP)
  apply inputStreamNumerator_total_wordFn third (A := A) (L := L) (W := W) (Z := Z)
    (D := fun z => coordinateDimension (inputDimension (Z z)))
    (Q := fun z => natJetIndex (2 * inputDimension (Z z)) (C z)
      ((if imag then inputDimension (Z z) else 0) + inputRhoRow (Z z) (I z)) (J z))
    (P := fun z => dyadicPointInputNumerator (Z z) (E z) (L z) (Point z))
    (T := fun z _ => 2 ^ E z) hA hW (coordinateDimension_unary hn) hq hZ hp ht
  · intro z k
    exact ⟨dyadicPointInputNumerator_abs_le _ _ _ _ _ (hexponent z),
      Nat.pow_le_pow_right (by norm_num) (hexponent z)⟩
  · intro z
    have h := hwidth z
    dsimp only [dyadicPointWorkingWidth] at h
    omega

/-- Every general raw scalar output has the original concrete product magnitude budget. -/
theorem dyadicPointEntryNumerator_abs_le (imag third : Bool) (z : List Bool)
    (exponent a L : ℕ) (point : List Bool) (c i j : ℕ) (hexponent : exponent ≤ L) :
    |dyadicPointEntryNumerator imag third z exponent a L point c i j| ≤
      (2 : ℤ) ^ rotationProductWidth a L (inputDimension z) (factorStreamLength third z) :=
  inputStreamNumerator_abs_le third z _ _ _ _ _ _ (fun k =>
    ⟨dyadicPointInputNumerator_abs_le _ _ _ _ _ hexponent,
      Nat.pow_le_pow_right (by norm_num) hexponent⟩)

/-- The output numerator fits the declared common general-point working width. -/
theorem dyadicPointEntryNumerator_fits (imag third : Bool) (z : List Bool)
    (exponent a L : ℕ) (point : List Bool) (c i j : ℕ) (hexponent : exponent ≤ L) :
    Fits (dyadicPointWorkingWidth third z a L)
      (dyadicPointEntryNumerator imag third z exponent a L point c i j) := by
  apply fits_of_abs_le_two_pow
    (dyadicPointEntryNumerator_abs_le imag third z exponent a L point c i j hexponent)
  dsimp only [dyadicPointWorkingWidth]
  omega

/-- The exact dyadic output denominator fits the same general-point working width. -/
theorem dyadicPointOutputDenominator_fits (third : Bool) (z : List Bool) (a L : ℕ) :
    Fits (dyadicPointWorkingWidth third z a L) ((2 : ℤ) ^ (a + 1)) := by
  apply fits_of_abs_le_two_pow (by rw [abs_of_nonneg (by positivity)])
  dsimp only [dyadicPointWorkingWidth]
  omega

/-- The rational word output for a framed value, first or second derivative entry. -/
def dyadicPointEntryWords (imag third : Bool) (z : List Bool)
    (exponent a L : ℕ) (point : List Bool) (component i j : ℕ) : List Bool :=
  rationalWords (dyadicPointWorkingWidth third z a L)
    (dyadicPointEntryNumerator imag third z exponent a L point component i j)
    ((2 : ℤ) ^ (a + 1))

/-- The concrete rational words for all three derivative orders are polynomial-time. -/
theorem dyadicPointEntryWords_mem_FP (imag third : Bool)
    {Z Point : List Bool → List Bool} {E A L C I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hPoint : Point ∈ FP) (hE : UnaryFn E) (hA : UnaryFn A)
    (hL : UnaryFn L) (hC : UnaryFn C) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hexponent : ∀ z, E z ≤ L z) :
    (fun z => dyadicPointEntryWords imag third (Z z) (E z) (A z) (L z)
      (Point z) (C z) (I z) (J z)) ∈ FP := by
  have hW := dyadicPointWorkingWidth_unary third hZ hA hL
  exact rationalWords_mem_FP
    (dyadicPointEntryNumerator_wordFn imag third hZ hPoint hE hA hL hW hC hI hJ
      hexponent (fun _ => le_rfl))
    ((WordFn.const hW 2).pow (hA.add (UnaryFn.const 1)))

/-- General rational outputs are polynomial-time with their size budget computed from input. -/
theorem dyadicPointWords_mem_FP (imag third : Bool)
    {Z Point : List Bool → List Bool} {E A C I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hPoint : Point ∈ FP) (hE : UnaryFn E) (hA : UnaryFn A)
    (hC : UnaryFn C) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun z => dyadicPointEntryWords imag third (Z z) (E z) (A z)
      (dyadicPointBitBudget (E z) (Point z)) (Point z) (C z) (I z) (J z)) ∈ FP :=
  dyadicPointEntryWords_mem_FP imag third hZ hPoint hE hA
    (dyadicPointBitBudget_unary hE hPoint) hC hI hJ (fun _ => Nat.le_max_left _ _)

/-- Decoding the concrete rational output gives exactly its integer numerator ratio. -/
theorem dyadicPointEntryWords_value (imag third : Bool) (z : List Bool)
    (exponent a L : ℕ) (point : List Bool) (c i j : ℕ) (hexponent : exponent ≤ L) :
    rationalWordValue (dyadicPointWorkingWidth third z a L)
      (dyadicPointEntryWords imag third z exponent a L point c i j) =
        (dyadicPointEntryNumerator imag third z exponent a L point c i j : ℚ) /
          (2 : ℚ) ^ (a + 1) := by
  rw [dyadicPointEntryWords, rationalWords_value
    (dyadicPointEntryNumerator_fits imag third z exponent a L point c i j hexponent)
    (dyadicPointOutputDenominator_fits _ _ _ _), Int.cast_pow, Int.cast_ofNat]

end Sandwich
