import SchubertSandwich.RelativizedClasses.LogarithmicInput
import SchubertSandwich.Paper.ConditionalTargetSelection
import SchubertSandwich.Encodings.NaturalBits
import Complexitylib.Classes.Containments.Internal.WitnessEnum
import Complexitylib.Classes.P.NatCodes
import Complexitylib.Classes.P.Cobham.Internal.Reverse
import Complexitylib.Classes.P.Range

/-! # Evaluation of an addressed truth table from unary rank -/

namespace Sandwich

open Complexity Encodings RelativizedClasses

/-- The table address length prescribed by the hardness comparison. -/
def hardAddressWidth (H : ℕ) (rank : List Bool) : ℕ :=
  H * Nat.clog 2 rank.length

/-- The address length can be produced in unary in polynomial time. -/
theorem hardAddressWidth_unary (H : ℕ) : UnaryFn (hardAddressWidth H) :=
  (UnaryFn.const H).mul (natClogTwo_unary (UnaryFn.length id_mem_FP))

/-- The full table length is polynomial-time in unary because its exponent is logarithmic. -/
theorem hardTableLength_unary (H : ℕ) : UnaryFn fun rank => 2 ^ hardAddressWidth H rank := by
  let M (z : List Bool) := (2 * (z.length + 1)) ^ H
  have hM : UnaryFn M :=
    ((UnaryFn.const 2).mul ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1))).pow_const H
  have htest : FPPred fun z =>
      Nat.clog 2 ((pairSnd z).length + 1) ≤ hardAddressWidth H (pairFst z) :=
    FPPred.le (natClogTwo_unary (UnaryFn.index.add (UnaryFn.const 1)))
      ((hardAddressWidth_unary H).comp pairFst_mem_FP)
  apply (hM.count htest).of_eq
  intro z
  have hle : 2 ^ hardAddressWidth H z ≤ M z := by
    unfold hardAddressWidth M
    rw [Nat.mul_comm H, pow_mul]
    exact Nat.pow_le_pow_left (two_pow_clog_le _) _
  have hlem : (Finset.range (M z)).filter
      (fun t => Nat.clog 2 (t + 1) ≤ hardAddressWidth H z) =
      Finset.range (2 ^ hardAddressWidth H z) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    omega
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, hlem, Finset.card_range]

/-- On a paired rank and unary address, output the same address in big-endian binary. -/
def hardAddressOfPair (H : ℕ) (wire : List Bool) : List Bool :=
  (Nat.toBitsLE (hardAddressWidth H (pairFst wire)) (pairSnd wire).length).reverse

/-- The address reader is polynomial-time. -/
theorem hardAddressOfPair_mem_FP (H : ℕ) : hardAddressOfPair H ∈ FP :=
  mem_FP_comp (toBitsLE_mem_FP ((hardAddressWidth_unary H).comp pairFst_mem_FP) UnaryFn.index)
    reverse_mem_FP

/-- The exponential-time language can be tested at an address of the selected table. -/
theorem hardTableAddress_mem_P (H : ℕ) {A : Language} (hA : A ∈ E) :
    hardAddressOfPair H ⁻¹' A ∈ P := by
  apply logarithmic_preimage_mem_P (hardAddressOfPair_mem_FP H) (H := H) _ hA
  intro z
  simp only [hardAddressOfPair, List.length_reverse, Nat.length_toBitsLE, hardAddressWidth]
  exact Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (pairFst_length_le z))

/-- The finite table address agrees with the fixed-width big-endian machine encoding. -/
theorem hardAddressOfPair_spec (H : ℕ) (rank : List Bool) (r : Fin (2 ^ hardAddressWidth H rank)) :
    hardAddressOfPair H (pair rank (unaryList r.val)) = List.ofFn (targetAddress r) := by
  simp only [hardAddressOfPair, pairFst_pair, pairSnd_pair, unaryList, List.length_replicate,
    ← bitsOfLenLE_eq_toBitsLE]
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hi : i < hardAddressWidth H rank := by simpa using hi₂
    rw [List.getElem_reverse]
    simp only [bitsOfLenLE_length, List.getElem_ofFn, targetAddress]
    rw [bitsOfLenLE_getElem _ _ _ (by omega)]
    simp only [Nat.testBit_eq_decide_div_mod_eq]

/-- The lexicographically indexed truth table of the fixed language at the prescribed length. -/
noncomputable def hardTableBits (H : ℕ) (A : Language) (rank : List Bool) : List Bool := by
  classical
  exact List.ofFn fun r : Fin (2 ^ hardAddressWidth H rank) =>
    decide (List.ofFn (targetAddress r) ∈ A)

/-- The whole truth table can be written in polynomial time from the unary rank. -/
theorem hardTableBits_mem_FP (H : ℕ) {A : Language} (hA : A ∈ E) :
    hardTableBits H A ∈ FP := by
  classical
  have h := fpPred_of_mem_P (hardTableAddress_mem_P H hA)
  let bit (rank : List Bool) (i : ℕ) :=
    decide (hardAddressOfPair H (pair rank (unaryList i)) ∈ A)
  have hbit : (fun z => [decide (hardAddressOfPair H z ∈ A)]) ∈ FP := FPPred.flag_mem_FP h
  have htable := bitwise_mem_FP (b := bit) (hardTableLength_unary H).mem_FP hbit
    (fun _ _ => rfl)
  apply mem_FP_of_eq htable
  intro rank
  unfold hardTableBits
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    have hj : j < 2 ^ hardAddressWidth H rank := by simpa using hj₂
    simp only [List.getElem_map, List.getElem_range, bit, List.getElem_ofFn]
    rw [hardAddressOfPair_spec H rank ⟨j, hj⟩]

end Sandwich
