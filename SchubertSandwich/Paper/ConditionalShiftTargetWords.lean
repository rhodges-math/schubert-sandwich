import SchubertSandwich.Paper.ConditionalTargetWitnessWire
import SchubertSandwich.Paper.RationalTargetWire
import SchubertSandwich.LinearProgramming.Words.Mul

/-! # Polynomial-time rational encoding of a dyadic target -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming

private def shiftedTargetField (code : List Bool) (j : ℕ) : ℕ :=
  let z := regularTargetReadNum code (j / 3)
  if j % 3 = 0 then z.toNat
  else if j % 3 = 1 then (-z).toNat
  else 2 ^ regularTargetCenterExponent code - 1

/-- Recode the dyadic center as the three unsigned fields of each rational coordinate. -/
def shiftedRationalTarget (d : ℕ) (code : List Bool) : List Bool :=
  let width := code.length + 2
  pair (unaryList width)
    ((List.range (3 * d)).flatMap fun j => Nat.toBitsLE width (shiftedTargetField code j))

private theorem shiftedTargetField_wordFn {C : List Bool → List Bool} {J : List Bool → ℕ}
    (hC : C ∈ FP) (hJ : UnaryFn J) :
    WordFn (fun x => (C x).length + 2) (fun x => (shiftedTargetField (C x) (J x) : ℤ)) := by
  let W := fun x => (C x).length + 2
  let z := fun x => regularTargetReadNum (C x) (J x / 3)
  have hW : UnaryFn W := (UnaryFn.length hC).add (UnaryFn.const 2)
  have hz : WordFn W z :=
    regularTargetReadNum_wordFn hC (hJ.div (UnaryFn.const 3)) hW (fun _ => by dsimp [W]; omega)
  have hs : FPPred fun x => z x < 0 :=
    FPPred.neg_of_wordFn hz fun x => boundedIntegerValue_fits (C x).length (W x) _ le_rfl
  have hzero := WordFn.const hW 0
  have hp : WordFn W (fun x => ((z x).toNat : ℤ)) := by
    apply (WordFn.ite hs hzero hz).of_eq
    intro x
    by_cases hx : z x < 0
    · rw [ite_eq_left hx, Int.toNat_eq_zero.mpr hx.le]
      norm_num
    · rw [ite_eq_right hx, Int.toNat_of_nonneg (le_of_not_gt hx)]
  have hn : WordFn W (fun x => ((-z x).toNat : ℤ)) := by
    apply (WordFn.ite hs hz.neg hzero).of_eq
    intro x
    by_cases hx : z x < 0
    · rw [ite_eq_left hx, Int.toNat_of_nonneg (neg_nonneg.mpr hx.le)]
    · rw [ite_eq_right hx, Int.toNat_eq_zero.mpr (neg_nonpos.mpr (le_of_not_gt hx))]
      norm_num
  have hden : WordFn W (fun x => ((2 ^ regularTargetCenterExponent (C x) - 1 : ℕ) : ℤ)) := by
    have hone := WordFn.const hW 1
    apply ((hone.mul_pow (regularTargetCenterExponent_unary hC)).sub hone).of_eq
    intro x
    rw [Nat.cast_sub (Nat.succ_le_of_lt (Nat.two_pow_pos _)), Nat.cast_pow]
    simp
  have hr := hJ.mod (UnaryFn.const 3)
  apply (WordFn.ite (FPPred.eq hr (UnaryFn.const 0)) hp
    (WordFn.ite (FPPred.eq hr (UnaryFn.const 1)) hn hden)).of_eq
  intro x
  dsimp only [shiftedTargetField, z]
  split_ifs <;> rfl

/-- The conversion runs in polynomial time in the code length and unary dimension. -/
theorem shiftedRationalTarget_mem_FP {D : List Bool → ℕ} {C : List Bool → List Bool}
    (hD : UnaryFn D) (hC : C ∈ FP) : (fun x => shiftedRationalTarget (D x) (C x)) ∈ FP := by
  have hW := (UnaryFn.length hC).add (UnaryFn.const 2)
  have hfield := shiftedTargetField_wordFn (mem_FP_comp pairFst_mem_FP hC) UnaryFn.idx
  have hbody := flatMap_range_mem_FP' ((UnaryFn.const 3).mul hD)
    (e := fun x j => Nat.toBitsLE ((C x).length + 2) (shiftedTargetField (C x) j))
    (mem_FP_of_eq hfield fun _ => word_natCast _ _)
  exact mem_FP_pair hW.mem_FP hbody

private theorem shiftedTargetField_lt (code : List Bool) (j : ℕ) :
    shiftedTargetField code j < 2 ^ (code.length + 2) := by
  let z := regularTargetReadNum code (j / 3)
  have hz : |z| < (2 : ℤ) ^ code.length := boundedIntegerValue_abs_lt _ _
  have hp : z.toNat < 2 ^ code.length := by
    apply (Int.toNat_lt_of_ne_zero (Nat.two_pow_pos _).ne').mpr
    exact_mod_cast (le_abs_self z).trans_lt hz
  have hn : (-z).toNat < 2 ^ code.length := by
    apply (Int.toNat_lt_of_ne_zero (Nat.two_pow_pos _).ne').mpr
    exact_mod_cast (neg_le_abs z).trans_lt hz
  have he : regularTargetCenterExponent code ≤ code.length :=
    (pairFst_length_le _).trans (pairFst_length_le _)
  have hm := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show code.length ≤ code.length + 2 by omega)
  unfold shiftedTargetField
  split_ifs
  · exact hp.trans_le hm
  · exact hn.trans_le hm
  · exact (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
      ((Nat.pow_le_pow_right (by decide) he).trans hm)

private theorem shiftedTargetField_read (d : ℕ) (code : List Bool) {j : ℕ} (hj : j < 3 * d) :
    fixedFieldValue (code.length + 2) (pairSnd (shiftedRationalTarget d code)) j =
      shiftedTargetField code j := by
  simp only [shiftedRationalTarget, pairSnd_pair, fixedFieldValue]
  rw [blockOf_flatMap (fun _ => Nat.length_toBitsLE _ _) _ _ hj, binValLE_toBitsLE,
    Nat.mod_eq_of_lt (shiftedTargetField_lt code j)]

/-- Interpreting the rational wire over the reals recovers exactly the dyadic center. -/
theorem shiftedRationalTarget_point {d : ℕ} (p : TargetDyadicPair d) :
    (fun i : Fin d => (rationalTargetPoint
      (rationalTargetCommonNum (shiftedRationalTarget d p.code) d)
      (rationalTargetCommonDen (shiftedRationalTarget d p.code) d) i : ℝ)) = p.center := by
  funext i
  let bits := shiftedRationalTarget d p.code
  have hw : rationalTargetFieldWidth bits = p.code.length + 2 := by
    simp [bits, shiftedRationalTarget, rationalTargetFieldWidth, unaryList]
  have hf (k : ℕ) (hk : k < 3) :
      fixedFieldValue (p.code.length + 2) (pairSnd bits) (3 * i.val + k) =
        if k = 0 then (p.centerNum i).toNat
        else if k = 1 then (-p.centerNum i).toNat else 2 ^ p.centerExponent - 1 := by
    rw [shiftedTargetField_read d p.code (by omega)]
    simp only [shiftedTargetField, show (3 * i.val + k) / 3 = i.val by omega,
      show (3 * i.val + k) % 3 = k by omega, regularTargetNum_read,
      regularTargetNumerators_at, (regularTargetRadius_read p).1]
  have hn : rationalTargetCoordinateNum bits i.val = p.centerNum i := by
    change (fixedFieldValue (rationalTargetFieldWidth bits) (pairSnd bits) (3 * i.val) : ℤ) -
      fixedFieldValue (rationalTargetFieldWidth bits) (pairSnd bits) (3 * i.val + 1) = _
    rw [hw, ← Nat.add_zero (3 * i.val), hf 0 (by decide), hf 1 (by decide)]
    simp only [↓reduceIte, Nat.one_ne_zero]
    exact Int.toNat_sub_toNat_neg _
  have hd : rationalTargetCoordinateDen bits i.val = (2 : ℤ) ^ p.centerExponent := by
    change (fixedFieldValue (rationalTargetFieldWidth bits) (pairSnd bits) (3 * i.val + 2) : ℤ) +
      1 = _
    rw [hw, hf 2 (by decide)]
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [Nat.cast_sub (Nat.succ_le_of_lt (Nat.two_pow_pos _)), Nat.cast_pow]
    simp
  change (rationalTargetPoint (rationalTargetCommonNum bits d)
    (rationalTargetCommonDen bits d) i : ℝ) = p.center i
  rw [rationalTargetPoint, rationalTargetCommon_fraction bits i.isLt, hn, hd, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_intCast, TargetDyadicPair.center, targetRadix, div_eq_mul_inv,
    Int.cast_pow]
  norm_num

end Sandwich
