import SchubertSandwich.Paper.ConditionalTargetCounting
import SchubertSandwich.Encodings.IntegerQueries
import SchubertSandwich.Encodings.BitstringLists
import SchubertSandwich.Encodings.NaturalBinaryOutput

/-! # The dyadic center and radius fields of a counting input -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming

/-- The common denominator exponent of the encoded target coordinates. -/
def regularTargetCenterExponent (code : List Bool) : ℕ := (pairFst (pairFst code)).length

/-- The read target exponent is the length of its unary field. -/
theorem regularTargetCenterExponent_unary {C : List Bool → List Bool} (hC : C ∈ FP) :
    UnaryFn fun x => regularTargetCenterExponent (C x) :=
  UnaryFn.length (mem_FP_comp (mem_FP_comp hC pairFst_mem_FP) pairFst_mem_FP)

/-- The denominator exponent of the encoded exclusion radius. -/
def regularTargetRadiusExponent (code : List Bool) : ℕ := (pairFst (pairSnd code)).length

/-- Read the unsigned radius numerator without expanding it to unary. -/
def regularTargetRadiusNum (code : List Bool) : ℕ :=
  binValLE (LinearProgramming.numBits code.length (pairSnd (pairSnd code)))

/-- The finite list of signed coordinate numerators has zero extension. -/
def regularTargetNumerators {d : ℕ} (p : TargetDyadicPair d) (i : ℕ) : ℤ :=
  (List.ofFn p.centerNum).getD i 0

/-- An in-range numerator is the corresponding coordinate of the dyadic vector. -/
theorem regularTargetNumerators_at {d : ℕ} (p : TargetDyadicPair d) (i : Fin d) :
    regularTargetNumerators p i.val = p.centerNum i := by
  unfold regularTargetNumerators
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]

/-- A coordinate numerator is read using the bitstring list of the dyadic encoding. -/
def regularTargetReadNum (code : List Bool) (i : ℕ) : ℤ :=
  boundedIntegerValue code.length (bitstringListAt (pairSnd (pairFst code)) i)

private theorem bitstringListAt_code (values : List (List Bool)) (i : ℕ) :
    bitstringListAt (bitstringListCode values) i = values.getD i [] := by
  simp only [bitstringListAt, bitstringListCode, pairSnd_pair]
  induction i generalizing values with
  | zero =>
    cases values with
    | nil => rfl
    | cons a values =>
      change pairFst (pair a [] ++ bitstringListBody values) = a
      rw [show pair a [] ++ bitstringListBody values = pair a (bitstringListBody values) by
        simp [pair], pairFst_pair]
  | succ i ih =>
    cases values with
    | nil =>
      rw [Function.iterate_succ_apply]
      simpa only [bitstringListBody, List.flatMap_nil, show pairSnd [] = [] from rfl,
        List.getD_nil] using ih []
    | cons a values =>
      rw [Function.iterate_succ_apply]
      change pairFst (pairSnd^[i] (pairSnd (pair a [] ++ bitstringListBody values))) = _
      rw [show pair a [] ++ bitstringListBody values = pair a (bitstringListBody values) by
        simp [pair], pairSnd_pair]
      simpa only [List.getD_cons_succ] using ih values

private theorem bitstringListAt_length_le (code : List Bool) (i : ℕ) :
    (bitstringListAt code i).length ≤ code.length := by
  unfold bitstringListAt
  refine (pairFst_length_le _).trans ?_
  induction i with
  | zero => exact pairSnd_length_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (pairSnd_length_le _).trans ih

/-- Reading the coded radius and exponents returns the given dyadic data. -/
theorem regularTargetRadius_read {d : ℕ} (p : TargetDyadicPair d) :
    regularTargetCenterExponent p.code = p.centerExponent ∧
      regularTargetRadiusExponent p.code = p.radiusExponent ∧
      regularTargetRadiusNum p.code = p.radiusNum := by
  have hcode : (pairSnd (pairSnd p.code)).length ≤ p.code.length :=
    (pairSnd_length_le _).trans (pairSnd_length_le _)
  have hlen : (DataEncode.bitstringEncode p.radiusNum).length ≤ p.code.length := by
    simpa only [TargetDyadicPair.code, pairSnd_pair] using hcode
  have hsize : p.radiusNum.size ≤ p.code.length := by
    have h := size_mul_two_le p.radiusNum
    omega
  have hpow := Nat.size_le.mp hsize
  constructor
  · simp [regularTargetCenterExponent, TargetDyadicPair.code, unaryList]
  · constructor
    · simp [regularTargetRadiusExponent, TargetDyadicPair.code, unaryList]
    · simp only [regularTargetRadiusNum, TargetDyadicPair.code, pairSnd_pair]
      change binValLE (LinearProgramming.numBits p.code.length
        (DataEncode.encode p.radiusNum).toBits) = p.radiusNum
      rw [LinearProgramming.numBits_toBits hpow, binValLE_toBitsLE, Nat.mod_eq_of_lt hpow]

/-- Reading the canonical code recovers exactly the signed coordinate vector. -/
theorem regularTargetNum_read {d : ℕ} (p : TargetDyadicPair d) (i : ℕ) :
    regularTargetReadNum p.code i = regularTargetNumerators p i := by
  have hlen : (bitstringListAt (pairSnd (pairFst p.code)) i).length ≤ p.code.length :=
    (bitstringListAt_length_le _ _).trans
      ((pairSnd_length_le _).trans (pairFst_length_le _))
  let values := List.ofFn p.centerNum
  have hread : bitstringListAt (pairSnd (pairFst p.code)) i =
      (values.map (DataEncode.bitstringEncode (α := ℤ))).getD i [] := by
    simp only [TargetDyadicPair.code, pairFst_pair, pairSnd_pair, bitstringListAt_code,
      values, List.map_ofFn]
    rfl
  unfold regularTargetReadNum regularTargetNumerators
  rw [hread] at hlen ⊢
  change boundedIntegerValue p.code.length
    ((values.map (DataEncode.bitstringEncode (α := ℤ))).getD i []) = values.getD i 0
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at hlen ⊢
  cases h : values[i]? with
  | none => simp
  | some v =>
    simp only [h, Option.map_some, Option.getD_some] at hlen
    simp only [Option.map_some, Option.getD_some]
    apply boundedIntegerValue_encode
    exact (natAbs_lt_two_pow_integer_length v).trans_le
      (Nat.pow_le_pow_right (by decide) hlen)

/-- A signed dyadic coordinate is a polynomial-time word at every adequate width. -/
theorem regularTargetReadNum_wordFn {C : List Bool → List Bool} {I W : List Bool → ℕ}
    (hC : C ∈ FP) (hI : UnaryFn I) (hW : UnaryFn W)
    (hwidth : ∀ z, (C z).length ≤ W z) :
    WordFn W fun z => regularTargetReadNum (C z) (I z) :=
  boundedIntegerValue_wordFn (UnaryFn.length hC) hW
    (bitstringListAt_mem_FP (mem_FP_comp (mem_FP_comp hC pairFst_mem_FP) pairSnd_mem_FP) hI)
    hwidth

end Sandwich
