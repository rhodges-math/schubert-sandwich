import SchubertSandwich.Paper.ConditionalTargetPrefixBits
import SchubertSandwich.Paper.ParameterFP
import SchubertSandwich.RelativizedClasses.Lengths
import SchubertSandwich.Encodings.NaturalBinaryOutput
import SchubertSandwich.ConditionalCounting.IntegerWireLists
import Complexitylib.Classes.P.DataEncode
import Complexitylib.Classes.P.Range
import Complexitylib.Classes.Containments.Internal.WitnessEnum

/-! # Polynomial-time binary coordinates of the selected target -/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses LinearProgramming

private def coordinateWidth (b : Polynomial ℕ) (rank : List Bool → ℕ)
    (a : List Bool → List Bool) (z : List Bool) : ℕ :=
  b.eval (rank z) * (coordinateDimension (rank z) * (a z).length) + 1

private def numeratorBit (b : Polynomial ℕ) (rank : List Bool → ℕ)
    (a : List Bool → List Bool) (wire : List Bool) : Prop :=
  let z := pairFst (pairFst wire)
  let i := (pairSnd (pairFst wire)).length + 1
  let j := (pairSnd wire).length
  let L := (a z).length
  let b' := b.eval (rank z)
  let k := coordinateDimension (rank z) * L - j / b'
  let r := k / i
  j % b' = 0 ∧ k % i = 0 ∧ 0 < r ∧ r ≤ L ∧
    ((a z)[r - 1]?).getD false = true

private instance (b : Polynomial ℕ) (rank : List Bool → ℕ) (a : List Bool → List Bool)
    (wire : List Bool) : Decidable (numeratorBit b rank a wire) := by
  unfold numeratorBit
  infer_instance

private theorem numeratorBit_fpPred (b : Polynomial ℕ) {rank : List Bool → ℕ}
    (hrank : UnaryFn rank) {a : List Bool → List Bool} (ha : a ∈ FP) :
    FPPred (numeratorBit b rank a) := by
  let z (wire : List Bool) := pairFst (pairFst wire)
  have hz : z ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hn := hrank.comp hz
  have hd := coordinateDimension_unary hn
  have hi := (UnaryFn.index.comp pairFst_mem_FP).add (UnaryFn.const 1)
  have hj := UnaryFn.index
  have hL := UnaryFn.length (mem_FP_comp hz ha)
  have hb' := polynomial_eval_unary b hn
  have hk := (hd.mul hL).sub (hj.div hb')
  have hr := hk.div hi
  have hzero : UnaryFn (fun _ => 0) := UnaryFn.const 0
  exact (FPPred.eq (hj.mod hb') hzero).and ((FPPred.eq (hk.mod hi) hzero).and
    ((FPPred.lt hzero hr).and ((FPPred.le hr hL).and
      (FPPred.getBit (mem_FP_comp hz ha) (hr.sub (UnaryFn.const 1))))))

/-- Each target coordinate can be written in binary from the rank, table and unary index. -/
def targetNumeratorBits (b : Polynomial ℕ) (rank : List Bool → ℕ)
    (a : List Bool → List Bool) (code : List Bool) : List Bool :=
  (List.range (coordinateWidth b rank a (pairFst code))).map fun j =>
    decide (numeratorBit b rank a (pair code (unaryList j)))

/-- The coordinate bits are produced by the two quotient and remainder tests. -/
theorem targetNumeratorBits_mem_FP (b : Polynomial ℕ) {rank : List Bool → ℕ}
    (hn : UnaryFn rank) {a : List Bool → List Bool} (ha : a ∈ FP) :
    targetNumeratorBits b rank a ∈ FP := by
  have hL := UnaryFn.length ha
  have hD := coordinateDimension_unary hn
  have hb := polynomial_eval_unary b hn
  have hW : UnaryFn (coordinateWidth b rank a) := (hb.mul (hD.mul hL)).add (UnaryFn.const 1)
  exact bitwise_mem_FP (hW.comp pairFst_mem_FP).mem_FP
    (FPPred.flag_mem_FP (numeratorBit_fpPred b hn ha)) (fun _ _ => rfl)

private theorem numeratorBit_value (b : Polynomial ℕ) (rank : List Bool → ℕ)
    (a : List Bool → List Bool) (z : List Bool)
    (i : Fin (coordinateDimension (rank z))) (j : ℕ) (hb : 0 < b.eval (rank z)) :
    decide (numeratorBit b rank a (pair (pair z (unaryList i.val)) (unaryList j))) =
      (targetPrefixNumerator (b.eval (rank z)) i ((a z).length + 1)
        (fun r : Fin (a z).length => (a z).get r)).testBit j := by
  rw [targetPrefixNumerator_read hb]
  unfold numeratorBit targetPrefixAddress targetCoordinateNumber
  simp only [pairFst_pair, pairSnd_pair, unaryList, List.length_replicate]
  split
  · rename_i h
    have h' : (coordinateDimension (rank z) * (a z).length - j / b.eval (rank z)) /
        (i.val + 1) - 1 < (a z).length := by omega
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
    rw [← List.getD_eq_getElem?_getD]
    exact List.getD_eq_getElem (a z) false h'
  · rename_i h
    simp only [Option.elim]
    apply decide_eq_false
    intro hh
    exact h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, Nat.lt_succ_of_le hh.2.2.2.1⟩

private theorem centerNum_eq_prefix {d L : ℕ} (b : ℕ) (a : Fin L → Bool) (i : Fin d) :
    (targetDyadicPair b a).centerNum i = targetPrefixNumerator b i (L + 1) a := by
  have hfull : targetPrefix b (targetCoordinateNumber i) (L + 1) a = targetFromBits b a i := by
    unfold targetPrefix targetFromBits
    rw [Finset.filter_true_of_mem]
    intro r _
    omega
  have h₁ := congrFun (targetDyadicPair_spec b a).1 i
  have h₂ := (targetPrefixNumerator_value b i (L + 1) a).trans hfull
  have he : ((targetDyadicPair b a).centerNum i : ℝ) =
      (targetPrefixNumerator b i (L + 1) a : ℝ) := by
    have hprod : ((targetDyadicPair b a).centerNum i : ℝ) * targetRadix (b * (d * L)) =
        (targetPrefixNumerator b i (L + 1) a : ℝ) * targetRadix (b * (d * L)) :=
      h₁.trans h₂.symm
    exact mul_right_cancel₀ (targetRadix_pos _).ne' hprod
  exact_mod_cast he

private theorem fullNumerator_lt {n L b : ℕ} (hn : 2 ≤ n) (hL : 2 ≤ L)
    (hb : Nat.clog 2 (100 * n) + 4 ≤ b) (a : Fin L → Bool)
    (i : Fin (coordinateDimension n)) :
    targetPrefixNumerator b i (L + 1) a < 2 ^ (b * (coordinateDimension n * L) + 1) := by
  have hradix : (2 : ℝ) * targetRadix b ≤ 1 :=
    (mul_le_mul_of_nonneg_left (targetRadix_antitone (by omega : 1 ≤ b)) (by positivity)).trans
      (by norm_num [targetRadix])
  have ht : targetFromBits b a i < 1 := ((encodedTargetInBox_spec hn hL hb a).1 i).2.trans_le hradix
  have hreal : (targetPrefixNumerator b i (L + 1) a : ℝ) <
      (2 : ℝ) ^ (b * (coordinateDimension n * L)) := by
    have he := congrFun (targetDyadicPair_spec b a).1 i
    change ((targetDyadicPair b a).centerNum i : ℝ) *
      targetRadix (b * (coordinateDimension n * L)) = _ at he
    rw [centerNum_eq_prefix b a i] at he
    push_cast at he
    rw [← he, targetRadix, mul_inv_lt_iff₀ (by positivity)] at ht
    simpa using ht
  exact (by exact_mod_cast hreal : targetPrefixNumerator b i (L + 1) a <
    2 ^ (b * (coordinateDimension n * L))).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- Serialize the nonnegative coordinate numerator by canonicalizing the binary value. -/
def targetNumeratorCode (b : Polynomial ℕ) (rank : List Bool → ℕ)
    (a : List Bool → List Bool) (code : List Bool) : List Bool :=
  (false :: DataEncode.bitstringEncode false) ++
    DataEncode.bitstringEncode (binValLE (targetNumeratorBits b rank a code)).bits ++ [true]

/-- The serialized coordinate numerator is computed in polynomial time. -/
theorem targetNumeratorCode_mem_FP (b : Polynomial ℕ) {rank : List Bool → ℕ}
    (hn : UnaryFn rank) {a : List Bool → List Bool} (ha : a ∈ FP) :
    targetNumeratorCode b rank a ∈ FP :=
  Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP _)
    (ConditionalCounting.boolListEncode_mem_FP
      (binaryValue_bits_mem_FP (targetNumeratorBits_mem_FP b hn ha)))) (constFn_mem_FP _)

/-- At a valid coordinate the serialized numerator is the corresponding dyadic coefficient. -/
theorem targetNumeratorCode_spec (b : Polynomial ℕ) (rank : List Bool → ℕ)
    (a : List Bool → List Bool) (z : List Bool)
    (hn : 2 ≤ rank z) (hL : 2 ≤ (a z).length)
    (hb : Nat.clog 2 (100 * rank z) + 4 ≤ b.eval (rank z))
    (i : Fin (coordinateDimension (rank z))) :
    targetNumeratorCode b rank a (pair z (unaryList i.val)) =
      DataEncode.bitstringEncode ((targetDyadicPair (b.eval (rank z))
        (fun r : Fin (a z).length => (a z).get r)).centerNum i) := by
  let A (r : Fin (a z).length) := (a z).get r
  let N := targetPrefixNumerator (b.eval (rank z)) i ((a z).length + 1) A
  let W := coordinateWidth b rank a z
  have hN : N < 2 ^ W := fullNumerator_lt hn hL hb A i
  have he : targetNumeratorBits b rank a (pair z (unaryList i.val)) = Nat.toBitsLE W N := by
    unfold targetNumeratorBits
    simp only [pairFst_pair, toBitsLE_eq_map_range]
    apply List.map_congr_left
    intro j _
    simpa only [Nat.testBit_eq_decide_div_mod_eq] using
      numeratorBit_value b rank a z i j (by omega)
  unfold targetNumeratorCode
  rw [he, binValLE_toBitsLE, Nat.mod_eq_of_lt hN, centerNum_eq_prefix]
  rw [bitstringEncode_int, decide_eq_false (not_lt_of_ge (Int.natCast_nonneg N))]
  simp only [Int.natAbs_natCast, List.cons_append, List.append_assoc]
  rfl

end Sandwich
