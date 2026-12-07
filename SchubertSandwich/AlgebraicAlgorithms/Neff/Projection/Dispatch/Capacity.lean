import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Core

/-! # A single split bound for all in-cap degree pairs -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private theorem size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le.mpr (h.trans_lt (Nat.size_le.mp le_rfl))

private theorem projectionParameterSize_mono {degree normalized cap : ℕ} (width precision : ℕ)
    (hd : degree ≤ cap) (hn : normalized ≤ cap) :
    (neffProjectionArmShape degree normalized width precision).parameterSize ≤
      (neffProjectionArmShape cap cap width precision).parameterSize := by
  have hb : integerMonicFactorCoefficientBits degree width ≤
      integerMonicFactorCoefficientBits cap width := by
    unfold integerMonicFactorCoefficientBits
    gcongr
  have hsep : integerRootSeparationBits normalized (integerMonicFactorCoefficientBits
    degree width) ≤
      integerRootSeparationBits cap (integerMonicFactorCoefficientBits cap width) := by
    unfold integerRootSeparationBits
    gcongr
  simp only [NeffRealSplitShape.parameterSize, neffProjectionArmShape, neffInputRecursionBudget]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (size_mono hn) 1) le_rfl) (size_mono (Nat.add_le_add_right hsep 10)))
    (size_mono (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hsep precision) hn) 7)))
      (size_mono (Nat.add_le_add_right hb 1))

private theorem splitParameterSize_le_encoding (s : NeffRealSplitShape) :
    s.parameterSize ≤ s.encode.length + 1 := by
  simp only [NeffRealSplitShape.encode, NeffRealSplitShape.parameterSize, pair_length,
    Nat.size_eq_bits_len]
  omega

/-- A uniform upper bound uses the compact shape for the largest degree pair. -/
def neffProjectionUniformSplitBound (constant power cap width precision : ℕ) : ℕ :=
  constant * ((neffProjectionArmShape cap cap width precision).encode.length + 1) ^ power

private theorem unary_fixed_pow {f : List Bool → ℕ} (hf : UnaryFn f) (n : ℕ) :
    UnaryFn (fun x => (f x) ^ n) := by
  induction n with
  | zero => exact UnaryFn.const 1
  | succ n ih => exact (ih.mul hf).of_eq (fun _ => (pow_succ _ _).symm)

/-- The common split bound is polynomial-time available even in unary. -/
theorem neffProjectionUniformSplitBound_unary (constant power : ℕ)
    {cap width precision : List Bool → ℕ} (hc : DirectoryNat cap) (hw : DirectoryNat width)
    (hp : DirectoryNat precision) :
    UnaryFn (fun x => neffProjectionUniformSplitBound constant power (cap x) (width x)
      (precision x)) :=
  (UnaryFn.const constant).mul (unary_fixed_pow ((UnaryFn.length
    (neffProjectionArmShape_encode_mem_FP hc hc hw hp)).add (UnaryFn.const 1)) power)

/-- The maximum-degree shape bounds the word exponent, clock, and register count for every arm. -/
theorem neffProjectionUniformSplitBound_spec {wordExponent : List Bool → ℕ}
    {family : List Bool → LayerSchedule} {constant power : ℕ}
    (hSplit : ∀ s : NeffRealSplitShape,
      let b := constant * s.parameterSize ^ power
      wordExponent s.encode ≤ b ∧ (family s.encode).depth ≤ b ∧ (family s.encode).width ≤ 2 ^ b)
    {degree normalized cap : ℕ} (width precision : ℕ) (hd : degree ≤ cap)
    (hn : normalized ≤ cap) :
    let s := neffProjectionArmShape degree normalized width precision
    let b := neffProjectionUniformSplitBound constant power cap width precision
    wordExponent s.encode ≤ b ∧ (family s.encode).depth ≤ b ∧ (family s.encode).width ≤ 2 ^ b := by
  intro s b
  have hs := (projectionParameterSize_mono width precision hd hn).trans
    (splitParameterSize_le_encoding (neffProjectionArmShape cap cap width precision))
  have hB : constant * s.parameterSize ^ power ≤ b :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
  obtain ⟨hQ, hClock, hWidth⟩ := hSplit s
  exact ⟨hQ.trans hB, hClock.trans hB, WithinExponent.mono hWidth hB⟩

end RelativizedClasses
