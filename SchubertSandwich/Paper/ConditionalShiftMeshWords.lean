import SchubertSandwich.Paper.ConditionalShiftScale
import SchubertSandwich.Paper.ConditionalTargetWitnessWire
import SchubertSandwich.Encodings.NaturalBits
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatDivision
import Mathlib.Algebra.Order.Floor.Div

/-! # Computing the shifted mesh from its positive dyadic radius -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming RelativizedClasses

/-- The shift address has polynomial-time unary length. -/
theorem shiftedGridBits_unary {D : List Bool → ℕ} (hD : UnaryFn D) :
    UnaryFn fun x => shiftedGridBits (D x) :=
  natClogTwo_unary (hD.add (UnaryFn.const 1))

private theorem shiftedMeshScale_directory {D : List Bool → ℕ} (hD : UnaryFn D) :
    DirectoryNat fun x => shiftedMeshScale (D x) :=
  let hcount := DirectoryNat.twoPow (shiftedGridBits_unary hD)
  let d := DirectoryNat.ofUnary hD
  ((DirectoryNat.constant 1000).mul hcount |>.mul d).mul
    (((DirectoryNat.constant (10 ^ 6)).mul (d.pow 3)).add (DirectoryNat.constant 1))

private def shiftedMeshRatio (d : ℕ) (code : List Bool) : ℕ :=
  (shiftedMeshScale d * 2 ^ regularTargetRadiusExponent code) ⌈/⌉ regularTargetRadiusNum code

/-- The exponent of the largest allowed dyadic side is the ceiling logarithm of a quotient. -/
def shiftedMeshExponentOfCode (d : ℕ) (code : List Bool) : ℕ :=
  Nat.clog 2 (shiftedMeshRatio d code)

private theorem shiftedMeshRatio_feasible {d : ℕ} (hd : 0 < d) (p : TargetDyadicPair d)
    (hτ : 0 < p.radius) (i : ℕ) :
    shiftedMeshRatio d p.code ≤ 2 ^ i ↔ targetRadix i ≤ p.radius / (shiftedMeshScale d : ℝ) := by
  have hp : 0 < p.radiusNum := by
    by_contra! h
    have hz : p.radiusNum = 0 := Nat.eq_zero_of_le_zero h
    simp [TargetDyadicPair.radius, hz] at hτ
  have hs : 0 < (shiftedMeshScale d : ℝ) := by
    unfold shiftedMeshScale shiftedGridCount
    positivity
  rw [shiftedMeshRatio, (regularTargetRadius_read p).2.1, (regularTargetRadius_read p).2.2,
    ceilDiv_le_iff_le_mul hp, targetRadix, ← one_div, le_div_iff₀ hs, div_mul_eq_mul_div, one_mul,
    TargetDyadicPair.radius, targetRadix, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

/-- On the canonical encoding, the arithmetic exponent is the paper's least feasible exponent. -/
theorem shiftedMeshExponent_read {d : ℕ} (hd : 0 < d) (p : TargetDyadicPair d)
    (hτ : 0 < p.radius) :
    shiftedMeshExponentOfCode d p.code = shiftedMeshExponent d p.radius := by
  have hspec := shiftedMeshExponent_spec hd p hτ
  have feasible (i : ℕ) : shiftedMeshExponentOfCode d p.code ≤ i ↔
      targetRadix i ≤ p.radius / (shiftedMeshScale d : ℝ) := by
    unfold shiftedMeshExponentOfCode
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact shiftedMeshRatio_feasible hd p hτ i
  exact le_antisymm ((feasible _).mpr hspec.1) (hspec.2.1 _ ((feasible _).mp le_rfl))

private theorem shiftedMeshRatio_directory {D : List Bool → ℕ} {C : List Bool → List Bool}
    (hD : UnaryFn D) (hC : C ∈ FP) : DirectoryNat fun x => shiftedMeshRatio (D x) (C x) := by
  have houter := mem_FP_comp hC pairSnd_mem_FP
  have he : UnaryFn fun x => regularTargetRadiusExponent (C x) :=
    UnaryFn.length (mem_FP_comp houter pairFst_mem_FP)
  have hb := LinearProgramming.numBits_mem_FP (UnaryFn.length hC)
    (mem_FP_comp houter pairSnd_mem_FP)
  have hR : DirectoryNat fun x => regularTargetRadiusNum (C x) := by
    simpa only [regularTargetRadiusNum, LinearProgramming.binValLE_eq_fromBitsLE,
      Function.comp_apply] using
      DirectoryNat.read hb
  have hM := (shiftedMeshScale_directory hD).mul (DirectoryNat.twoPow he)
  refine (((hM.add hR).sub (DirectoryNat.constant 1)).div hR).congr fun x => ?_
  rw [shiftedMeshRatio, Nat.ceilDiv_eq_add_pred_div]

/-- The exact exponent is computable in polynomial time with unary output. -/
theorem shiftedMeshExponent_unary {D : List Bool → ℕ} {C : List Bool → List Bool}
    (hD : UnaryFn D) (hC : C ∈ FP) :
    UnaryFn fun x => shiftedMeshExponentOfCode (D x) (C x) :=
  ((shiftedMeshRatio_directory hD hC).sub (DirectoryNat.constant 1)).size_unary.of_eq
    (fun x => (clog_two_eq_size_pred (shiftedMeshRatio (D x) (C x))).symm)

end Sandwich
