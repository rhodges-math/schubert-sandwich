import SchubertSandwich.Permanents.WeightedEncodingRead
import SchubertSandwich.Encodings.NaturalBinaryOutput

/-! # Signed matrix input for permanent and determinant calculations

An entry has a sign bit followed by a fixed number of little-endian magnitude bits.
The order, total entry width and row-major array use the common weighted-matrix format.
-/

namespace Permanents

open Complexity Encodings LinearProgramming

/-- A sign bit followed by an unsigned magnitude of the specified width. -/
def signedWeightWord (W : ℕ) (a : ℤ) : List Bool :=
  decide (a < 0) :: Nat.toBitsLE W a.natAbs

private def signMagnitudeValue (W : ℕ) (a : ℤ) : ℕ := Nat.fromBitsLE (signedWeightWord W a)

private theorem word_signMagnitudeValue (W : ℕ) (a : ℤ) :
    word (W + 1) (signMagnitudeValue W a : ℤ) = signedWeightWord W a := by
  have hlen : (signedWeightWord W a).length = W + 1 := by
    simp only [signedWeightWord, Nat.length_toBitsLE, List.length_cons]
  rw [word_natCast, signMagnitudeValue, ← hlen, Nat.toBitsLE_fromBitsLE]

/-- Encode a square integer matrix in row-major order with one sign bit per entry. -/
def signedMatrixCode (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : List Bool :=
  weightedMatrixCode n (W + 1) (fun i j => signMagnitudeValue W (A i j))

/-- The signed matrix writer packs one sign-magnitude word per row-major entry. -/
theorem signedMatrixCode_eq_pack (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    signedMatrixCode n W A = packWeightedWords n (W + 1)
      ((List.finRange (n * n)).flatMap fun k =>
        let ij := finProdFinEquiv.symm k
        signedWeightWord W (A ij.1 ij.2)) := by
  unfold signedMatrixCode weightedMatrixCode vecStr
  congr 1
  have hindex : (List.finRange (n * n)).map Fin.val = List.range (n * n) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, List.length_range]
    · intro k _ _
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.val_cast]
  rw [← hindex, List.flatMap_map]
  apply List.flatMap_congr
  intro k _
  simp only [dite_eq_left k.isLt, word_signMagnitudeValue]

/-- The bit preceding each entry's magnitude indicates a negative sign. -/
def signedEntryNegative (code : List Bool) (i j : ℕ) : Bool :=
  ((weightedWordAt code i j)[0]?).getD false

/-- Read the magnitude of an entry, interpreting any missing bits as zero. -/
def signedEntryMagnitude (code : List Bool) (i j : ℕ) : ℕ :=
  binValLE ((weightedWordAt code i j).drop 1)

/-- Read a signed entry from its sign and magnitude. -/
def signedEntry (code : List Bool) (i j : ℕ) : ℤ :=
  let a := (signedEntryMagnitude code i j : ℤ)
  if signedEntryNegative code i j then -a else a

/-- Every signed entry has magnitude bounded by the declared word width. -/
theorem abs_signedEntry_le (code : List Bool) (i j : ℕ) :
    |signedEntry code i j| ≤ (2 : ℤ) ^ weightedWidth code := by
  have hlen : ((weightedWordAt code i j).drop 1).length ≤ weightedWidth code := by
    rw [List.length_drop, weightedWordAt, length_blockOf]
    exact Nat.sub_le _ _
  have hm : signedEntryMagnitude code i j ≤ 2 ^ weightedWidth code :=
    (binValLE_lt ((weightedWordAt code i j).drop 1)).le.trans
      (Nat.pow_le_pow_right (by decide) hlen)
  unfold signedEntry
  split <;> simp only [abs_neg, Int.abs_natCast] <;> exact_mod_cast hm

/-- Widen a read sign-magnitude entry to a polynomial signed working word. -/
theorem signedEntry_wordFn {Z : List Bool → List Bool} {W I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hW : UnaryFn W) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hwidth : ∀ z, weightedWidth (Z z) ≤ W z) :
    WordFn W (fun z => signedEntry (Z z) (I z) (J z)) := by
  have hbits := drop_mem_FP (weightedWordAt_mem_FP hZ hI hJ) (UnaryFn.const 1)
  have hmagnitude : WordFn W (fun z => (signedEntryMagnitude (Z z) (I z) (J z) : ℤ)) :=
    (binaryValue_wordFn hW hbits (fun z => by
      simpa only [List.length_drop, weightedWordAt, length_blockOf] using
        (Nat.sub_le _ 1).trans (hwidth z))).of_eq fun _ => by
          rw [signedEntryMagnitude, LinearProgramming.binValLE_eq_fromBitsLE]
  have hnegative : FPPred (fun z => signedEntryNegative (Z z) (I z) (J z) = true) :=
    FPPred.of_flag (weightedBit_mem_FP hZ hI hJ (UnaryFn.const 0))
  exact WordFn.ite hnegative hmagnitude.neg hmagnitude

/-- The integer matrix represented by a signed code. -/
def signedMatrixEntries (code : List Bool) :
    Matrix (Fin (weightedOrder code)) (Fin (weightedOrder code)) ℤ :=
  fun i j => signedEntry code i.val j.val

private theorem signedEntry_code {n W : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) (h : (A i j).natAbs < 2 ^ W) :
    signedEntry (signedMatrixCode n W A) i.val j.val = A i j := by
  have hw : weightedWordAt (signedMatrixCode n W A) i.val j.val = signedWeightWord W (A i j) :=
    (weightedWordAt_code (W + 1) (fun r c => signMagnitudeValue W (A r c)) i j).trans
      (word_signMagnitudeValue W (A i j))
  have hs : signedEntryNegative (signedMatrixCode n W A) i.val j.val = decide (A i j < 0) := by
    rw [signedEntryNegative, hw]
    rfl
  have hm : signedEntryMagnitude (signedMatrixCode n W A) i.val j.val = (A i j).natAbs := by
    rw [signedEntryMagnitude, hw]
    simp only [signedWeightWord, List.drop_succ_cons, List.drop_zero, binValLE_toBitsLE,
      Nat.mod_eq_of_lt h]
  by_cases ha : A i j < 0
  · simp [signedEntry, hs, hm, ha, abs_of_neg ha]
  · simp [signedEntry, hs, hm, ha, abs_of_nonneg (le_of_not_gt ha)]

/-- The counting function used between the signed and zero-one permanent reductions. -/
def signedPermanent (code : List Bool) : ℕ := (Matrix.permanent (signedMatrixEntries code)).toNat

/-- A fitting encoded matrix evaluates to the nonnegative part of its signed permanent. -/
theorem signedPermanent_code {n W : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, (A i j).natAbs < 2 ^ W) :
    signedPermanent (signedMatrixCode n W A) = (Matrix.permanent A).toNat := by
  have hn : weightedOrder (signedMatrixCode n W A) = n := weightedOrder_code _ _ _
  generalize hc : signedMatrixCode n W A = code
  rw [hc] at hn
  have hperm {m : ℕ} (hm : m = n) (B : Matrix (Fin m) (Fin m) ℤ)
      (hB : ∀ i j, B (Fin.cast hm.symm i) (Fin.cast hm.symm j) = A i j) :
      Matrix.permanent B = Matrix.permanent A := by
    subst m
    have heq : B = A := funext fun i => funext (hB i)
    rw [heq]
  unfold signedPermanent
  congr 1
  apply hperm hn
  intro i j
  change signedEntry code i.val j.val = _
  rw [← hc]
  exact signedEntry_code A i j (hA i j)

end Permanents
