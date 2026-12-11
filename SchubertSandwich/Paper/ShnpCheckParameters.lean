import SchubertSandwich.Paper.ShnpCertificateSound
import SchubertSandwich.Paper.ShnpGramTest
import SchubertSandwich.Paper.ParameterFP
import SchubertSandwich.RelativizedClasses.Lengths
import SchubertSandwich.ConditionalCounting.IntegerWireLists
import SchubertSandwich.Encodings.FixedFields
import SchubertSandwich.Encodings.NaturalBinaryOutput
import SchubertSandwich.Encodings.WordWidths
import SchubertSandwich.Paper.ConditionalTargetDigits
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.DirectoryNatArithmetic

/-! # Fields and parameters of the strong-hardness certificate check

The check reads its input `pair 1ⁿ (pair 1ᴸ (pair w (pair z bits)))`: a rank `n`, a length
`L`, a word `w`, a triple code `z`, and the grid numerators as `d` fixed-width fields of `bits`
(`Sandwich.shnpField`). From these it forms the tolerance exponent `T = b(n) · 4d(L + 2)`, the
grid exponent `q = T + 5d + 24`, the serialized grid point, the rational value and Jacobian
numerators at precision `q`, and the target numerators of (6.23) at the common denominator
`2^(b(n) d L)`. Every one of these is a polynomial-time number or word.
-/

noncomputable section

namespace Sandwich

open Complexity ConditionalCounting Encodings LinearProgramming RelativizedClasses

/-- The rank, read in unary. -/
def shnpRank (x : List Bool) : ℕ := (pairFst x).length

/-- The word length, read in unary. -/
def shnpLength (x : List Bool) : ℕ := (pairFst (pairSnd x)).length

/-- The word. -/
def shnpWord (x : List Bool) : List Bool := pairFst (pairSnd (pairSnd x))

/-- The triple code of the certificate. -/
def shnpTriple (x : List Bool) : List Bool := pairFst (pairSnd (pairSnd (pairSnd x)))

/-- The grid fields of the certificate. -/
def shnpBits (x : List Bool) : List Bool := pairSnd (pairSnd (pairSnd (pairSnd x)))

/-- The source dimension `d = 2n²`. -/
def shnpDim (x : List Bool) : ℕ := coordinateDimension (shnpRank x)

/-- The tolerance exponent `T = b(n) · 4d(L + 2)`. -/
def shnpRadiusExp (b : Polynomial ℕ) (x : List Bool) : ℕ :=
  b.eval (shnpRank x) * targetRadiusExponent (shnpDim x) (shnpLength x)

/-- The grid exponent `q = T + 5d + 24`. -/
def shnpGrid (b : Polynomial ℕ) (x : List Bool) : ℕ :=
  shnpGridExponent (shnpDim x) (shnpRadiusExp b x)

/-- The grid numerator in coordinate `i`, read from a field of width `q + 1`. -/
def shnpField (b : Polynomial ℕ) (x : List Bool) (i : ℕ) : ℕ :=
  fixedFieldValue (shnpGrid b x + 1) (shnpBits x) i

/-- The serialized grid point. -/
def shnpPointCode (b : Polynomial ℕ) (x : List Bool) : List Bool :=
  DataEncode.bitstringEncode (List.ofFn fun i : Fin (shnpDim x) => (shnpField b x i : ℤ))

/-- The arithmetic width of the rational value and Jacobian numerators. -/
def shnpNumWidth (b : Polynomial ℕ) (x : List Bool) : ℕ :=
  dyadicCenterWorkingWidth (shnpTriple x) (shnpGrid b x) (shnpGrid b x) (shnpPointCode b x)

/-- A value (`c = 0`) or Jacobian column (`c = j + 1`) numerator in row `r`. -/
def shnpNum (b : Polynomial ℕ) (x : List Bool) (c r : ℕ) : ℤ :=
  dyadicCenterCoordinateNumerator (shnpTriple x) (shnpGrid b x) (shnpGrid b x)
    (shnpPointCode b x) c r

/-- The evaluation precision exponent `a` of the common denominator `2^(a + 2)`. -/
def shnpPrecision (b : Polynomial ℕ) (x : List Bool) : ℕ :=
  cubeEvaluationPrecision (inputDimension (shnpTriple x)) (shnpGrid b x)

/-- The common denominator of the numerators. -/
def shnpDen (b : Polynomial ℕ) (x : List Bool) : ℤ :=
  cubeCenterDenominator (inputDimension (shnpTriple x)) (shnpGrid b x)

/-- The target denominator exponent `E = b(n) d L`. -/
def shnpTargetExp (b : Polynomial ℕ) (x : List Bool) : ℕ :=
  b.eval (shnpRank x) * (shnpDim x * shnpLength x)

/-- The target numerator of coordinate `i` for a word `w`, at the denominator `2^(b d L)`. -/
def shnpTargetNum (b d L : ℕ) (w : List Bool) (i : ℕ) : ℤ :=
  ∑ r ∈ Finset.range L, if w[r]?.getD false = true then 2 ^ (b * (d * L - (i + 1) * (r + 1)))
    else 0

/-- The target numerator of coordinate `i` read from the input. -/
def shnpTarget (b : Polynomial ℕ) (x : List Bool) (i : ℕ) : ℤ :=
  shnpTargetNum (b.eval (shnpRank x)) (shnpDim x) (shnpLength x) (shnpWord x) i

/-- The width used for the value comparisons. -/
def shnpValueWidth (b : Polynomial ℕ) (x : List Bool) : ℕ :=
  shnpNumWidth b x + shnpLength x + shnpTargetExp b x + shnpPrecision b x +
    shnpRadiusExp b x + 8

/-- The exponent of the entry bound `2^B` of the integer Gram matrix. -/
def shnpGramEntryExp (b : Polynomial ℕ) (x : List Bool) : ℕ :=
  2 * shnpRadiusExp b x + 2 * shnpNumWidth b x + 2 * shnpPrecision b x + shnpDim x + 8

/-- The width used for fraction-free elimination on the integer Gram matrix. -/
def shnpGramWidth (b : Polynomial ℕ) (x : List Bool) : ℕ :=
  2 * ((shnpDim x + shnpGramEntryExp b x + 1) * (shnpDim x + 1)) + 2

/-! ### Polynomial time -/

variable (b : Polynomial ℕ) {X : List Bool → List Bool}

/-- The fields of the input are polynomial-time. -/
theorem shnpFields_mem_FP :
    shnpWord ∈ FP ∧ shnpTriple ∈ FP ∧ shnpBits ∈ FP ∧ UnaryFn shnpRank ∧ UnaryFn shnpLength := by
  have h3 : (fun x => pairSnd (pairSnd (pairSnd x))) ∈ FP :=
    mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP
  refine ⟨mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairFst_mem_FP,
    mem_FP_comp h3 pairFst_mem_FP, mem_FP_comp h3 pairSnd_mem_FP,
    UnaryFn.length pairFst_mem_FP, UnaryFn.length (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)⟩

/-- The rank, dimension, exponents and widths are polynomial-time in unary. -/
theorem shnpParameters_unary (hX : X ∈ FP) :
    UnaryFn (fun y => shnpRank (X y)) ∧ UnaryFn (fun y => shnpLength (X y)) ∧
      UnaryFn (fun y => shnpDim (X y)) ∧ UnaryFn (fun y => shnpRadiusExp b (X y)) ∧
      UnaryFn (fun y => shnpGrid b (X y)) ∧ UnaryFn (fun y => shnpTargetExp b (X y)) ∧
      UnaryFn (fun y => shnpPrecision b (X y)) := by
  obtain ⟨-, hZ, -, hn, hL⟩ := shnpFields_mem_FP
  have hn' := hn.comp hX
  have hL' := hL.comp hX
  have hd := coordinateDimension_unary hn'
  have hb := polynomial_eval_unary b hn'
  have hT : UnaryFn fun y => shnpRadiusExp b (X y) :=
    hb.mul (((UnaryFn.const 4).mul hd).mul (hL'.add (UnaryFn.const 2)))
  have hq : UnaryFn fun y => shnpGrid b (X y) :=
    (hT.add ((UnaryFn.const 5).mul hd)).add (UnaryFn.const 24)
  have hZX : (fun y => shnpTriple (X y)) ∈ FP := mem_FP_comp (f := X) (g := shnpTriple) hX hZ
  exact ⟨hn', hL', hd, hT, hq, hb.mul (hd.mul hL'), cubeEvaluationPrecision_unary hZX hq⟩

/-- A grid field is a fitting nonnegative word of width `q + 2`. -/
theorem shnpField_wordFn (hX : X ∈ FP) {I : List Bool → ℕ} (hI : UnaryFn I) :
    WordFn (fun y => shnpGrid b (X y) + 2) (fun y => (shnpField b (X y) (I y) : ℤ)) := by
  obtain ⟨-, -, hB, -, -⟩ := shnpFields_mem_FP
  obtain ⟨-, -, -, -, hq, -, -⟩ := shnpParameters_unary b hX
  have hBX : (fun y => shnpBits (X y)) ∈ FP := mem_FP_comp (f := X) (g := shnpBits) hX hB
  have hblock := blockOf_mem_FP (hq.add (UnaryFn.const 1)) hBX hI
  have h := binaryValue_wordFn (hq.add (UnaryFn.const 2)) hblock fun y => by
    rw [length_blockOf]
    omega
  refine h.of_eq fun y => ?_
  simp only [shnpField, fixedFieldValue, LinearProgramming.binValLE_eq_fromBitsLE]

/-- A grid field is below `2^(q + 1)`. -/
theorem shnpField_lt (x : List Bool) (i : ℕ) : shnpField b x i < 2 ^ (shnpGrid b x + 1) :=
  fixedFieldValue_lt _ _ _

/-- A grid field fits its word of width `q + 2`. -/
theorem shnpField_fits (x : List Bool) (i : ℕ) :
    Fits (shnpGrid b x + 2) (shnpField b x i : ℤ) := by
  unfold Fits
  rw [abs_of_nonneg (by positivity), show shnpGrid b x + 2 - 1 = shnpGrid b x + 1 by omega]
  exact_mod_cast shnpField_lt b x i

/-- A grid field is a polynomial-time binary number. -/
theorem shnpField_directory (hX : X ∈ FP) {I : List Bool → ℕ} (hI : UnaryFn I) :
    DirectoryNat fun y => shnpField b (X y) (I y) := by
  obtain ⟨-, -, hB, -, -⟩ := shnpFields_mem_FP
  obtain ⟨-, -, -, -, hq, -, -⟩ := shnpParameters_unary b hX
  have hBX : (fun y => shnpBits (X y)) ∈ FP := mem_FP_comp (f := X) (g := shnpBits) hX hB
  simpa only [shnpField, fixedFieldValue, LinearProgramming.binValLE_eq_fromBitsLE] using
    DirectoryNat.read (blockOf_mem_FP (hq.add (UnaryFn.const 1)) hBX hI)

/-- The serialized grid point is polynomial-time. -/
theorem shnpPointCode_mem_FP (hX : X ∈ FP) : (fun y => shnpPointCode b (X y)) ∈ FP := by
  obtain ⟨-, -, hd, -, -, -, -⟩ := shnpParameters_unary b hX
  exact nonnegativeIntVectorEncode_mem_FP hd
    (shnpField_wordFn b (mem_FP_comp pairFst_mem_FP hX) UnaryFn.index)
    (fun y i => shnpField_fits b (X y) i) (fun _ _ => Int.natCast_nonneg _)

/-- The numerator width is polynomial-time in unary. -/
theorem shnpNumWidth_unary (hX : X ∈ FP) : UnaryFn fun y => shnpNumWidth b (X y) := by
  obtain ⟨-, hZ, -, -, -⟩ := shnpFields_mem_FP
  obtain ⟨-, -, -, -, hq, -, -⟩ := shnpParameters_unary b hX
  have hZX : (fun y => shnpTriple (X y)) ∈ FP := mem_FP_comp (f := X) (g := shnpTriple) hX hZ
  exact dyadicCenterWorkingWidth_unary hZX hq hq (shnpPointCode_mem_FP b hX)

/-- The value and Jacobian numerators are polynomial-time words. -/
theorem shnpNum_wordFn (hX : X ∈ FP) {C R : List Bool → ℕ} (hC : UnaryFn C) (hR : UnaryFn R) :
    WordFn (fun y => shnpNumWidth b (X y)) fun y => shnpNum b (X y) (C y) (R y) := by
  obtain ⟨-, hZ, -, -, -⟩ := shnpFields_mem_FP
  obtain ⟨-, -, -, -, hq, -, -⟩ := shnpParameters_unary b hX
  have hZX : (fun y => shnpTriple (X y)) ∈ FP := mem_FP_comp (f := X) (g := shnpTriple) hX hZ
  exact dyadicCenterCoordinateNumerator_wordFn hZX hq hq (shnpPointCode_mem_FP b hX) hC hR

/-- The value and Jacobian numerators fit the numerator width. -/
theorem shnpNum_fits (x : List Bool) (c r : ℕ) : Fits (shnpNumWidth b x) (shnpNum b x c r) :=
  dyadicCenterCoordinateNumerator_fits _ _ _ _ c r

/-- The common denominator is a polynomial-time word at every polynomial-time width. -/
theorem shnpDen_wordFn (hX : X ∈ FP) {W : List Bool → ℕ} (hW : UnaryFn W) :
    WordFn W fun y => shnpDen b (X y) := by
  obtain ⟨-, -, -, -, -, -, ha⟩ := shnpParameters_unary b hX
  exact ((WordFn.const hW 2).pow (ha.add (UnaryFn.const 2))).of_eq fun y => rfl

/-- The target numerators are polynomial-time words at every polynomial-time width. -/
theorem shnpTarget_wordFn (hX : X ∈ FP) {W I : List Bool → ℕ} (hW : UnaryFn W)
    (hI : UnaryFn I) : WordFn W fun y => shnpTarget b (X y) (I y) := by
  obtain ⟨hw, -, -, -, -⟩ := shnpFields_mem_FP
  have hX1 : (fun y => X (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hX
  obtain ⟨hn, hL, hd, -, -, -, -⟩ := shnpParameters_unary b hX1
  have hb := polynomial_eval_unary b hn
  have hI1 := hI.comp pairFst_mem_FP
  have hexp : UnaryFn fun y => b.eval (shnpRank (X (pairFst y))) *
      (shnpDim (X (pairFst y)) * shnpLength (X (pairFst y)) -
        (I (pairFst y) + 1) * ((pairSnd y).length + 1)) :=
    hb.mul ((hd.mul hL).sub ((hI1.add (UnaryFn.const 1)).mul
      (UnaryFn.idx.add (UnaryFn.const 1))))
  have hwX : (fun y => shnpWord (X (pairFst y))) ∈ FP :=
    mem_FP_comp (f := fun y => X (pairFst y)) (g := shnpWord) hX1 hw
  have hterm := WordFn.ite (FPPred.getBit hwX UnaryFn.idx)
    ((WordFn.const (hW.comp pairFst_mem_FP) 2).pow hexp) (WordFn.zero (hW.comp pairFst_mem_FP))
  obtain ⟨-, hL0, -, -, -, -, -⟩ := shnpParameters_unary b hX
  exact WordFn.sum hW hL0 hterm

/-- The target numerators are nonnegative and below `2^(L + E)`. -/
theorem shnpTargetNum_bounds (b d L : ℕ) (w : List Bool) (i : ℕ) :
    0 ≤ shnpTargetNum b d L w i ∧ shnpTargetNum b d L w i < 2 ^ (L + b * (d * L)) := by
  unfold shnpTargetNum
  constructor
  · exact Finset.sum_nonneg fun r _ => by split <;> positivity
  · calc
      _ ≤ ∑ r ∈ Finset.range L, (2 : ℤ) ^ (b * (d * L)) := by
        apply Finset.sum_le_sum
        intro r _
        split
        · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        · positivity
      _ = L * 2 ^ (b * (d * L)) := by simp
      _ < 2 ^ L * 2 ^ (b * (d * L)) := by
        gcongr
        exact_mod_cast Nat.lt_two_pow_self
      _ = 2 ^ (L + b * (d * L)) := by rw [pow_add]

/-- The value width and the Gram width are polynomial-time in unary. -/
theorem shnpWidths_unary (hX : X ∈ FP) :
    UnaryFn (fun y => shnpValueWidth b (X y)) ∧ UnaryFn (fun y => shnpGramWidth b (X y)) := by
  obtain ⟨-, hL, hd, hT, -, hE, ha⟩ := shnpParameters_unary b hX
  have hW := shnpNumWidth_unary b hX
  have hB : UnaryFn fun y => shnpGramEntryExp b (X y) :=
    (((((UnaryFn.const 2).mul hT).add ((UnaryFn.const 2).mul hW)).add
      ((UnaryFn.const 2).mul ha)).add hd).add (UnaryFn.const 8)
  exact ⟨((((hW.add hL).add hE).add ha).add hT).add (UnaryFn.const 8),
    ((UnaryFn.const 2).mul (((hd.add hB).add (UnaryFn.const 1)).mul
      (hd.add (UnaryFn.const 1)))).add (UnaryFn.const 2)⟩

end Sandwich
