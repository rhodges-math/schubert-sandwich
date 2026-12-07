import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordImport
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.CircuitReadout
import Mathlib.Data.List.OfFn
import Complexitylib.Classes.P.NatCodes

/-! # Decode the dense signed coefficient input into modular words -/

namespace RelativizedClasses

open Complexity Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem signedInputBits_toList (i : ℤ) (width : ℕ) :
    List.ofFn (signedInputBits (decide (i < 0)) (fun j : Fin width => i.natAbs.testBit j.val)) =
      decide (i < 0) :: Nat.toBitsLE width i.natAbs := by
  rw [List.ofFn_succ]
  congr 1
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_ofFn, toBitsLE_eq_map_range, List.getElem?_map]
  by_cases h : j < width
  · rw [dite_eq_left h, List.getElem?_eq_getElem (by simpa only [List.length_range] using h),
      List.getElem_range]
    simp only [Option.map_some, signedInputBits, Fin.val_succ, Nat.add_one_ne_zero,
      dite_false, Nat.add_sub_cancel, Nat.testBit_eq_decide_div_mod_eq]
  · rw [dite_eq_right h, List.getElem?_eq_none (by
      simpa only [List.length_range] using (le_of_not_gt h))]
    rfl

/-- The packed input has one short signed integer field per coefficient. -/
def RootApproximationData.packedCoefficientBits (input : RootApproximationData) :
    Fin ((input.degree + 1) * (input.coefficientBits + 1)) → Bool :=
  (bitSource (input.coefficientBits + 1)).packBlocks (fun i =>
    signedInputBits (decide (input.coefficient i < 0)) (fun j => (input.coefficient
      i).natAbs.testBit j.val))

/-- The packed input block at a coefficient index contains its sign followed by its magnitude
bits. -/
theorem RootApproximationData.packedCoefficientBits_at (input : RootApproximationData) (i : Fin
    (input.degree + 1))
    (bit : Fin (input.coefficientBits + 1)) :
    input.packedCoefficientBits ⟨i.val * (input.coefficientBits + 1) + bit.val,
      block_address_lt i bit⟩ =
      signedInputBits (decide (input.coefficient i < 0)) (fun j => (input.coefficient
        i).natAbs.testBit j.val) bit := by
  simp only [RootApproximationData.packedCoefficientBits, LayerSchedule.packBlocks,
    block_address_div i bit,
    block_address_mod i bit, dite_eq_left bit.isLt]

/-- The packed source has exactly the bits of the existing list encoding. -/
theorem RootApproximationData.packedCoefficientBits_toList (input : RootApproximationData) :
    List.ofFn input.packedCoefficientBits = input.literals := by
  rw [List.ofFn_mul]
  unfold RootApproximationData.literals
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  have h : (fun bit : Fin (input.coefficientBits + 1) =>
      input.packedCoefficientBits ⟨i.val * (input.coefficientBits + 1) + bit.val,
        block_address_lt i bit⟩) =
      signedInputBits (decide (input.coefficient i < 0))
        (fun j => (input.coefficient i).natAbs.testBit j.val) :=
    funext (input.packedCoefficientBits_at i)
  rw [h, signedInputBits_toList]

/-- One block is used for each signed coefficient, keeping its sign and its existing low bits. -/
def denseCoefficientRoute (q width wire : ℕ) : AddressedGate :=
  let W := (signedInputSchedule q).width
  let i := wire / W
  let bit := wire % W
  if bit < width + 1 then .copy (i * (width + 1) + bit) else .constant false

/-- Pad each magnitude with zeros and convert the sign before any arithmetic. -/
abbrev denseCoefficientSchedule (q degree width : ℕ) : LayerSchedule :=
  (bitSource ((degree + 1) * (width + 1))).routeInto ((signedInputSchedule q).replicate
    (degree + 1))
    (denseCoefficientRoute q width)

private theorem denseCoefficientRoute_packed (input : RootApproximationData) (q : ℕ)
    (hwidth : input.coefficientBits ≤ 2 ^ q) :
    let S := signedInputSchedule q
    let B := S.replicate (input.degree + 1)
    (fun w : Fin B.literalCount => (denseCoefficientRoute q input.coefficientBits w.val).eval
      ((bitSource ((input.degree + 1) * (input.coefficientBits + 1))).contents
        input.packedCoefficientBits 0)) =
      S.packBlocks (fun row => signedInputBits (decide (input.coefficient row < 0))
        (fun j => (input.coefficient row).natAbs.testBit j.val)) := by
  intro S B
  funext wire
  obtain ⟨row, bit, h⟩ := exists_block_address wire
  have hd : wire.val / (signedInputSchedule q).width = row.val := by
    rw [h]; exact block_address_div row bit
  have hm : wire.val % (signedInputSchedule q).width = bit.val := by
    rw [h]; exact block_address_mod row bit
  have hS : S.width = (signedInputSchedule q).width := rfl
  simp only [denseCoefficientRoute, LayerSchedule.packBlocks, hS, hd, hm]
  by_cases hb : bit.val < input.coefficientBits + 1
  · have hfit : bit.val < S.literalCount :=
      hb.trans_le (Nat.add_le_add_right hwidth 1)
    rw [ite_eq_left hb, dite_eq_left hfit, AddressedGate.eval]
    let i : Fin ((input.degree + 1) * (input.coefficientBits + 1)) :=
      ⟨row.val * (input.coefficientBits + 1) + bit.val, block_address_lt row ⟨bit.val, hb⟩⟩
    change (bitSource _).contents input.packedCoefficientBits 0 i.val = _
    rw [bitSource_contents, input.packedCoefficientBits_at row ⟨bit.val, hb⟩]
    by_cases hzero : bit.val = 0 <;> simp [signedInputBits, hzero]
  · rw [ite_eq_right hb, AddressedGate.eval]
    by_cases hfit : bit.val < S.literalCount
    · have hb' : input.coefficientBits ≤ bit.val - 1 := by omega
      have fit := input.coefficient_fits row
      have hg : (input.coefficient row).natAbs < 2 ^ (bit.val - 1) :=
        fit.trans_le (Nat.pow_le_pow_right (by decide) hb')
      rw [dite_eq_left hfit]
      simp only [signedInputBits, dite_eq_right (show bit.val ≠ 0 by omega),
        Nat.testBit_lt_two_pow hg]
    · rw [dite_eq_right hfit]

/-- The register at coefficient i contains the polynomial's exact signed coefficient modulo the work
base. -/
theorem denseCoefficientSchedule_bit (input : RootApproximationData) (q : ℕ)
    (hwidth : input.coefficientBits ≤ 2 ^ q) (row : Fin (input.degree + 1)) (bit : Fin (2 ^ q)) :
    (denseCoefficientSchedule q input.degree input.coefficientBits).contents
      input.packedCoefficientBits
      (denseCoefficientSchedule q input.degree input.coefficientBits).depth
      (row.val * (signedInputSchedule q).width + bit.val) =
      modularBit (input.coefficient row : Word q) bit := by
  let S := signedInputSchedule q
  let j := bit.castLE S.resultCount_le
  rw [LayerSchedule.routeInto_contents, denseCoefficientRoute_packed input q hwidth]
  change (S.replicate _).contents _ S.depth (row.val * S.width + j.val) = _
  rw [S.replicate_contents]
  change S.contents _ S.depth bit.val = _
  rw [← S.eval_eq_contents _ bit]
  exact signedInputSchedule_eval (input.coefficient row) bit

end RelativizedClasses
