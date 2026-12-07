import SchubertSandwich.Paper.ConditionalEndpointStaticPolynomials
import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabBasicBranches
import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabReadback

/-! # Indexed off-pivot, bin and endpoint tests using the new constant wires -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses MvPolynomial PolynomialSystems

attribute [local irreducible] targetSlabGates targetSlabPivotWord targetSlabSlotWord
  targetMachineOutputGate targetMachineChartSource targetSlabBranchSource targetSlabBranchFree

private theorem wirePower {V : List Bool → ℕ} (hv : UnaryFn V) :
    DirectoryNat (fun x => 3 ^ V x) := unaryPowThree_bits_mem_FP hv

private abbrev freeCount := targetSlabBranchFree
private abbrev dimension := targetSlabBranchDimension
private abbrev source := targetSlabBranchSource

private abbrev gateCount (x : List Bool) : ℕ :=
  (pairFst (targetSlabGates (pairFst x))).length

private theorem gateCount_unary : UnaryFn gateCount :=
  .length (mem_FP_comp (mem_FP_comp pairFst_mem_FP targetSlabGates_mem_FP) pairFst_mem_FP)

private abbrev chartCount (x : List Bool) : ℕ :=
  freeCount x + (dimension x + dimension x)

private theorem chartCount_unary : UnaryFn chartCount :=
  targetSlabBranchFree_unary.add
    (targetSlabBranchDimension_unary.add targetSlabBranchDimension_unary)

private abbrev constantStart (x : List Bool) : ℕ :=
  chartCount x + gateCount x + freeCount x

private theorem constantStart_unary : UnaryFn constantStart :=
  (chartCount_unary.add gateCount_unary).add targetSlabBranchFree_unary

private abbrev slot (x : List Bool) : ℕ :=
  Nat.fromBitsLE (targetSlabSlotWord (pairFst x))

private theorem slot_directory : DirectoryNat slot := .read targetSlabBranchSlot_mem_FP

private abbrev pivot (x : List Bool) : ℕ :=
  targetSlabUnaryAddress (dimension x) (targetSlabPivotWord (pairFst x))

private theorem pivot_unary : UnaryFn pivot :=
  targetSlabUnaryAddress_unary targetSlabBranchDimension_unary
    (mem_FP_comp pairFst_mem_FP targetSlabPivotWord_mem_FP)

/-- A linear output and midpoint, and one product of a half-length and slack,
give the three coefficient positions of the off-pivot equation. -/
def endpointOffPivotBranch (x : List Bool) : List Bool :=
  let i := targetSlabUnaryAddress (dimension x) (pairSnd x)
  let j := constantStart x + i * 4
  let out := 3 ^ (chartCount x + targetMachineOutputGate (source x) i)
  let mid := 3 ^ j
  let half := 3 ^ (j + 1)
  let slack := 3 ^ (freeCount x + (dimension x + i))
  let code := if i = pivot x then smallShiftWord 0 0
    else endpointThreeTermsWord (slot x) out mid (half + slack) 1 (-1) (-1)
  staticSlabCoefficientReply code (targetSlabBitWord (pairFst x))

/-- The off-pivot equation uses only polynomial-size template data. -/
theorem endpointOffPivotBranch_mem_FP : endpointOffPivotBranch ∈ FP := by
  let i := targetSlabUnaryAddress_unary targetSlabBranchDimension_unary pairSnd_mem_FP
  let j := constantStart_unary.add (i.mul (.const 4))
  let out := chartCount_unary.add (targetMachineOutputGate_unary targetSlabBranchSource_mem_FP i)
  let slack := targetSlabBranchFree_unary.add (targetSlabBranchDimension_unary.add i)
  have coeff := endpointThreeTermsWord_mem_FP slot_directory (wirePower out) (wirePower j)
    ((wirePower (j.add (.const 1))).add (wirePower slack)) 1 (-1) (-1)
  have hcode := FPPred.ite_mem_FP (FPPred.eq i pivot_unary) (constFn_mem_FP (smallShiftWord 0 0))
    coeff
  exact staticSlabCoefficientReply_mem_FP hcode targetSlabBranchBit_mem_FP

/-- The endpoint atom uses the pivot output, the product of tolerance and slack,
and the free output coordinate. -/
def endpointFreeOutputBranch (x : List Bool) : List Bool :=
  let i := pivot x
  let out := 3 ^ (chartCount x + targetMachineOutputGate (source x) i)
  let tolerance := 3 ^ (constantStart x + dimension x * 4)
  let slack := 3 ^ (freeCount x + (dimension x + i))
  let y := 3 ^ (constantStart x + dimension x * 4 + 1)
  staticSlabCoefficientReply
    (endpointThreeTermsWord (slot x) out (tolerance + slack) y 1 1 (-1))
    (targetSlabBitWord (pairFst x))

/-- The three endpoint monomials are recognized by their compact addresses. -/
theorem endpointFreeOutputBranch_mem_FP : endpointFreeOutputBranch ∈ FP := by
  let out := chartCount_unary.add (targetMachineOutputGate_unary targetSlabBranchSource_mem_FP
    pivot_unary)
  let tolerance := constantStart_unary.add (targetSlabBranchDimension_unary.mul (.const 4))
  let slack := targetSlabBranchFree_unary.add (targetSlabBranchDimension_unary.add pivot_unary)
  have coeff := endpointThreeTermsWord_mem_FP slot_directory (wirePower out)
    ((wirePower tolerance).add (wirePower slack)) (wirePower (tolerance.add (.const 1))) 1 1 (-1)
  exact staticSlabCoefficientReply_mem_FP coeff targetSlabBranchBit_mem_FP

/-- The two normal bounds and the slack bound compare two squares or a square and one. -/
def endpointNormalBinBranch (x : List Bool) : List Bool :=
  let fields := pairSnd x
  let i := targetSlabUnaryAddress (dimension x) (pairFst fields)
  let side := Nat.fromBitsLE (pairSnd fields)
  let normal := 3 ^ (freeCount x + i)
  let slack := 3 ^ (freeCount x + (dimension x + i))
  let lower := 3 ^ (constantStart x + i * 4 + 2)
  let upper := 3 ^ (constantStart x + i * 4 + 3)
  let code := if side = 0 then endpointThreeTermsWord (slot x) (normal + normal)
      (lower + lower) 0 1 (-1) 0
    else if side = 1 then endpointThreeTermsWord (slot x) (upper + upper) (normal + normal) 0
      1 (-1) 0
    else endpointThreeTermsWord (slot x) 0 (slack + slack) 0 1 (-1) 0
  staticSlabCoefficientReply code (targetSlabBitWord (pairFst x))

/-- The bin case uses a short test tag and bounded exponents for the four wires. -/
theorem endpointNormalBinBranch_mem_FP : endpointNormalBinBranch ∈ FP := by
  let fields := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  let side := DirectoryNat.read (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP)
  let i := targetSlabUnaryAddress_unary targetSlabBranchDimension_unary fields
  let start := constantStart_unary.add (i.mul (.const 4))
  let square {v : List Bool → ℕ} (hv : UnaryFn v) :=
    (wirePower hv).add (wirePower hv)
  let normal := square (targetSlabBranchFree_unary.add i)
  let slack := square (targetSlabBranchFree_unary.add (targetSlabBranchDimension_unary.add i))
  let lower := square (start.add (.const 2))
  let upper := square (start.add (.const 3))
  have hLo := endpointThreeTermsWord_mem_FP slot_directory normal lower (.constant 0) 1 (-1) 0
  have hHi := endpointThreeTermsWord_mem_FP slot_directory upper normal (.constant 0) 1 (-1) 0
  have hSlack := endpointThreeTermsWord_mem_FP slot_directory (.constant 0) slack (.constant 0)
    1 (-1) 0
  exact staticSlabCoefficientReply_mem_FP (FPPred.ite_mem_FP (side.eq (.constant 0)) hLo
    (FPPred.ite_mem_FP (side.eq (.constant 1)) hHi hSlack)) targetSlabBranchBit_mem_FP

variable {ι : Type*} {d f L : ℕ} {src : List Bool} {p : TargetRationalProgram ι}
  {free : ι ≃ Fin f} {literals : RationalProgramLiterals p} {lo : ι → ℤ}
  {out : Fin d → Fin p.size} {Dout : Fin d → ι → Fin p.size}
  {m : Fin d → Fin (targetRadiusExponent d L + 1)}

local notation "V" => (squaredSlabVars f p.size d + (d * 4 + 1))

/-- The off-pivot branch reads the gate and three wire numbers from the given chart. -/
theorem endpointOffPivotBranch_spec (data : TargetSlabReadback src p free literals lo out Dout m)
    (start bit : ℕ) (j i : Fin d) (sgn full : Bool) {mon : ℕ} (fits : mon < 3 ^ (V + 1)) :
    let req := targetSlabRequest src start j.val mon bit
    let name := endpointSlabWireOrder p free
    endpointOffPivotBranch (pair req i.val.bits) = [false, signedCoefficientBit
      ((rename name (endpointSlabAtom p literals.literal lo out Dout j full
        (.inl ((j, sgn), .inr (.inr i))))).coeff (denseMonomial (V + 1) 3 mon)) bit] := by
  obtain ⟨hs, _, hp, ha, hb⟩ := targetSlabRequest_fields src start j.val mon bit
  simp only [endpointOffPivotBranch, pivot, constantStart, chartCount, freeCount, dimension,
    gateCount, source, slot, targetSlabBranchFree, targetSlabBranchDimension,
      targetSlabBranchSource,
    targetSlabGates, pairFst_pair, pairSnd_pair, hs, hp, ha, hb, data.freeCount, data.dimension,
    data.gateCount, targetSlabUnaryAddress, Nat.fromBitsLE_bits, min_eq_left i.isLt.le,
    min_eq_left j.isLt.le, data.outputAt, endpointSlabAtom]
  by_cases h : i = j
  · simp only [h, ite_true, map_zero, AddMonoidAlgebra.coeff_zero, endpointStaticReply_read,
      Finsupp.zero_apply]
  · have distinct : i.val ≠ j.val := fun e => h (Fin.ext e)
    rw [ite_eq_right h, ite_eq_right distinct]
    simp only [map_sub, map_add, map_mul, rename_X]
    rw [← endpointSlabWire_gate (d := d) p free (out i), ← endpointSlabWire_slack p free i]
    have hmid := endpointSlabWire_constant p free (.midpoint i)
    have hhalf := endpointSlabWire_constant p free (.halfLength i)
    rw [(endpointConstantOrder_values i).1] at hmid
    change _ = f + (d + d) + p.size + f + i.val * 4 at hmid
    rw [(endpointConstantOrder_values i).2.1] at hhalf
    have nhalf : _ = f + (d + d) + p.size + f + i.val * 4 + 1 := hhalf.trans
      (Nat.add_assoc (squaredSlabVars f p.size d) (i.val * 4) 1).symm
    rw [← nhalf, ← hmid, endpointOffPivotWord_spec fits, endpointStaticReply_read]

/-- The output branch reads the pivot equation, with the free coordinate at the last slot. -/
theorem endpointFreeOutputBranch_spec (data : TargetSlabReadback src p free literals lo out Dout m)
    (start bit : ℕ) (j : Fin d) (full : Bool) {mon : ℕ} (fits : mon < 3 ^ (V + 1)) :
    let req := targetSlabRequest src start j.val mon bit
    let name := endpointSlabWireOrder p free
    endpointFreeOutputBranch (pair req []) = [false, signedCoefficientBit
      ((rename name (endpointSlabAtom p literals.literal lo out Dout j full (.inr (.inr ())))).coeff
        (denseMonomial (V + 1) 3 mon)) bit] := by
  obtain ⟨hs, _, hp, ha, hb⟩ := targetSlabRequest_fields src start j.val mon bit
  simp only [endpointFreeOutputBranch, pivot, constantStart, chartCount, freeCount, dimension,
    gateCount, source, slot, targetSlabBranchFree, targetSlabBranchDimension,
      targetSlabBranchSource,
    targetSlabGates, pairFst_pair, hs, hp, ha, hb, data.freeCount, data.dimension, data.gateCount,
    targetSlabUnaryAddress, Nat.fromBitsLE_bits, min_eq_left j.isLt.le, data.outputAt,
    endpointSlabAtom, map_add, map_mul, map_sub, rename_X]
  have htol := endpointSlabWire_constant (d := d) p free .tolerance
  simp only [endpointConstantOrder_tolerance] at htol
  change _ = f + (d + d) + p.size + f + d * 4 at htol
  have hy := congrArg Fin.val (endpointSlabWireOrder_output (d := d) p free)
  simp only [Fin.val_last] at hy
  have nY : _ = f + (d + d) + p.size + f + d * 4 + 1 := hy.trans
    (Nat.add_assoc (squaredSlabVars f p.size d) (d * 4) 1).symm
  rw [← endpointSlabWire_gate (d := d) p free (out j), ← endpointSlabWire_slack p free j,
    ← nY, ← htol, endpointFreeOutputWord_spec fits, endpointStaticReply_read]

/-- The ordered bin addresses point to the matching pair of squares. -/
theorem endpointNormalBinBranch_spec (data : TargetSlabReadback src p free literals lo out Dout m)
    (start bit : ℕ) (j i : Fin d) (side : Fin 3) (full : Bool) {mon : ℕ}
    (fits : mon < 3 ^ (V + 1)) :
    let req := targetSlabRequest src start j.val mon bit
    let name := endpointSlabWireOrder p free
    endpointNormalBinBranch (pair req (pair i.val.bits side.val.bits)) =
      [false, signedCoefficientBit ((rename name (endpointSlabAtom p literals.literal lo out Dout j
        full (.inr (.inl (.inr (.inr (i, side))))))).coeff (denseMonomial (V + 1) 3 mon)) bit] := by
  obtain ⟨hs, _, _, ha, hb⟩ := targetSlabRequest_fields src start j.val mon bit
  simp only [endpointNormalBinBranch, constantStart, chartCount, freeCount, dimension, gateCount,
    slot, targetSlabBranchFree, targetSlabBranchDimension, targetSlabBranchSource, targetSlabGates,
    pairFst_pair, pairSnd_pair, hs, ha, hb, data.freeCount, data.dimension, data.gateCount,
    targetSlabUnaryAddress, Nat.fromBitsLE_bits, min_eq_left i.isLt.le, endpointSlabAtom]
  rw [show f + (d + d) + p.size + f = squaredSlabVars f p.size d from rfl,
    ← endpointSlabWire_normal p free i, ← endpointSlabWire_slack p free i]
  have lower := endpointSlabWire_constant p free (.lower i)
  have upper := endpointSlabWire_constant p free (.upper i)
  rw [(endpointConstantOrder_values i).2.2.1] at lower
  rw [(endpointConstantOrder_values i).2.2.2] at upper
  have loAddr : _ = squaredSlabVars f p.size d + i.val * 4 + 2 :=
    lower.trans (Nat.add_assoc (squaredSlabVars f p.size d) (i.val * 4) 2).symm
  have hiAddr : _ = squaredSlabVars f p.size d + i.val * 4 + 3 :=
    upper.trans (Nat.add_assoc (squaredSlabVars f p.size d) (i.val * 4) 3).symm
  rw [← loAddr, ← hiAddr]
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun t => ?_) k) side
  · simp only [Fin.val_zero, ite_true, Fin.cases_zero, map_sub, map_pow, rename_X]
    rw [endpointBinSquaresWord_spec fits, endpointStaticReply_read]
  · simp only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.reduceEqDiff, ite_false, ite_true,
      Fin.cases_succ, Fin.cases_zero, map_sub, map_pow, rename_X]
    rw [endpointBinSquaresWord_spec fits, endpointStaticReply_read]
  · have h : t = 0 := Subsingleton.elim _ _
    subst t
    simp only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.reduceEqDiff, ite_false,
      Fin.cases_succ, map_sub, map_one, map_pow, rename_X]
    rw [endpointSlackWord_spec fits, endpointStaticReply_read]

end Sandwich
