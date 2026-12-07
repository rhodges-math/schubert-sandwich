import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.FactorBankRouting
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionSeparated
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.BitTests
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Dense parallel derivatives from falling factorial coefficient weights -/

namespace RelativizedClasses

open Complexity Polynomial Finset
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The derivative coefficient uses one input word and a bounded falling-factorial product. -/
def derivativeFactorGate (q order coefficient term factor bit : ℕ) : AddressedGate :=
  if factor = 0 then
    if term = 0 ∧ coefficient + order < 2 ^ q then
      .copy ((coefficient + order) * 2 ^ q + bit)
    else .constant false
  else if factor ≤ order then
    .constant ((coefficient + order - (factor - 1)).testBit bit)
  else .constant (decide (bit = 0))

private def derivativeFactorValue {q : ℕ} (p : (Word q)[X]) (order coefficient term factor
    : ℕ) : Word q :=
  if factor = 0 then if term = 0 then p.coeff (coefficient + order) else 0
  else if factor ≤ order then (coefficient + order - (factor - 1) : ℕ) else 1

/-- One product per coefficient gives the derivative row in the ordinary word order. -/
abbrev derivativeTensor (q order : ℕ) : LayerSchedule :=
  wordProductSums (bitSource (2 ^ q * 2 ^ q)) q (wordProductFactorRoute q (derivativeFactorGate
    q order))

/-- Gather the words into the dense derivative prefix. -/
abbrev parallelDerivativeSchedule (q order : ℕ) : LayerSchedule :=
  (derivativeTensor q order).routeInto (bitSource (2 ^ q * 2 ^ q))
    (fun wire => .copy (wire / (2 ^ q) * (wordSumSchedule q).width + wire % (2 ^ q)))

private theorem derivativeFactorGate_eval {q : ℕ} (p : (Word q)[X]) (hp : p.natDegree < 2 ^ q)
    (order : ℕ) (coefficient term j bit : Fin (2 ^ q)) :
    (derivativeFactorGate q order coefficient.val term.val j.val bit.val).eval
      ((bitSource _).contents (polynomialPrefixBits p) 0) =
      modularBit (derivativeFactorValue p order coefficient.val term.val j.val) bit := by
  unfold derivativeFactorGate derivativeFactorValue
  by_cases h0 : j.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    by_cases ht : term.val = 0
    · rw [ite_eq_left ht]
      by_cases hk : coefficient.val + order < 2 ^ q
      · rw [ite_eq_left ⟨ht, hk⟩, AddressedGate.eval]
        let i : Fin (2 ^ q) := ⟨coefficient.val + order, hk⟩
        change (bitSource _).contents (polynomialPrefixBits p) 0 (polynomialPrefixAddress i
          bit).val = _
        rw [bitSource_contents, polynomialPrefixBits_at]
      · rw [ite_eq_right (fun h => hk h.2), AddressedGate.eval,
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (hp.trans_le (le_of_not_gt hk))]
        simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
    · rw [ite_eq_right ht, ite_eq_right (fun h => ht h.1), AddressedGate.eval]
      simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases hj : j.val ≤ order
    · rw [ite_eq_left hj, ite_eq_left hj, AddressedGate.eval, modularBit_natCast]
    · rw [ite_eq_right hj, ite_eq_right hj, AddressedGate.eval, modularBit_one]

private theorem derivativeFactorProduct {q : ℕ} (p : (Word q)[X]) {order : ℕ} (h : order < 2 ^ q)
    (coefficient term : ℕ) :
    (∏ j ∈ range (2 ^ q), derivativeFactorValue p order coefficient term j) =
      if term = 0 then (derivative^[order] p).coeff coefficient else 0 := by
  let f := derivativeFactorValue p order coefficient term
  have hp : (∏ j ∈ range (order + 1), f j) = ∏ j ∈ range (2 ^ q), f j := by
    apply Finset.prod_subset (Finset.range_subset_range.mpr (Nat.succ_le_of_lt h))
    intro j _ hj
    have hg : order < j := by simpa only [mem_range, Nat.lt_succ_iff, not_le] using hj
    simp only [f, derivativeFactorValue, ite_eq_right (by omega : j ≠ 0), ite_eq_right
      (not_le.mpr hg)]
  rw [← hp, Finset.prod_range_succ']
  change (∏ j ∈ range order, f (j + 1)) * (if term = 0 then p.coeff (coefficient + order)
    else 0) = _
  by_cases ht : term = 0
  · rw [ite_eq_left ht, ite_eq_left ht, coeff_iterate_derivative, nsmul_eq_mul,
    Nat.descFactorial_eq_prod_range,
      Nat.cast_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j + 1 ≤ order := Nat.succ_le_of_lt (mem_range.mp hj)
    simp only [f, derivativeFactorValue, Nat.add_one_ne_zero, ite_false, ite_eq_left hj',
      Nat.add_sub_cancel]
  · rw [ite_eq_right ht, ite_eq_right ht, mul_zero]

/-- All the coefficient words agree with the ordinary iterated derivative. -/
theorem parallelDerivativeSchedule_eval {q order : ℕ} (p : (Word q)[X]) (hp : p.natDegree < 2 ^ q)
    (horder : order < 2 ^ q) (degree bit : Fin (2 ^ q)) :
    (parallelDerivativeSchedule q order).circuit.eval (polynomialPrefixBits p)
      (polynomialPrefixAddress degree bit) =
      modularBit ((derivative^[order] p).coeff degree.val) bit := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    AddressedGate.eval]
  change (derivativeTensor q order).contents _ (derivativeTensor q order).depth
    ((degree.val * 2 ^ q + bit.val) / (2 ^ q) * (wordSumSchedule q).width +
      (degree.val * 2 ^ q + bit.val) % (2 ^ q)) = _
  rw [block_address_div degree bit, block_address_mod degree bit]
  refine (wordProductSums_routedContents (source := bitSource (2 ^ q * 2 ^ q))
    (factor := derivativeFactorGate q order) (polynomialPrefixBits p) (derivativeFactorValue
      p order)
    (derivativeFactorGate_eval p hp order) degree bit).trans ?_
  congr 1
  simp_rw [derivativeFactorProduct p horder]
  classical
  rw [Finset.sum_eq_single (0 : Fin (2 ^ q))]
  · rfl
  · intro j _ hj
    exact ite_eq_right (fun h => hj (Fin.ext h))
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem derivativeFactorDirectory {q order : List Bool → ℕ}
    (hq : UnaryFn q) (hr : DirectoryNat order)
    {shape : List Bool → List Bool} {o term j bit : List Bool → ℕ}
    (hs : shape ∈ FP) (ho : DirectoryNat o) (ht : DirectoryNat term) (hj : DirectoryNat j)
    (hb : DirectoryNat bit) :
    DirectoryGate (fun x => derivativeFactorGate (q (shape x)) (order (shape x)) (o x) (term x)
      (j x) (bit x)) := by
  let n := (DirectoryNat.twoPow hq).comp hs
  let r := hr.comp hs
  let zero := DirectoryNat.constant 0
  let one := DirectoryNat.constant 1
  let sum := ho.add r
  exact .branch (hj.eq zero)
    (.branch ((ht.eq zero).and (sum.lt n)) (.copy ((sum.mul n).add hb)) (DirectoryGate.constant
      false))
    (.branch (hj.le r) (.literal ((sum.sub (hj.sub one)).testBit hb)) (.test (hb.eq zero)))

/-- The factorial factors need no long precomputation in the directory. -/
theorem parallelDerivativeDirectory {q order : List Bool → ℕ} (hq : UnaryFn q) (hr : DirectoryNat
    order) :
    LayerDirectory (fun x => parallelDerivativeSchedule (q x) (order x)) := by
  let n := DirectoryNat.twoPow hq
  let W := n.mul n
  have route : DirectoryRouter (fun shape _ wire =>
      wordProductFactorRoute (q shape) (derivativeFactorGate (q shape) (order shape)) wire) := by
    apply wordProductFactorDirectory hq
    intro shape o term j bit hs ho ht hj hb
    exact derivativeFactorDirectory hq hr hs ho ht hj hb
  have tensor : LayerDirectory (fun x => derivativeTensor (q x) (order x)) :=
    wordProductSumsDirectory (LayerDirectory.source W) hq route
  apply tensor.routeInto (LayerDirectory.source W)
  intro shape layer wire hs _ hw
  let w := n.comp hs
  exact .copy (((hw.div w).mul ((wordSumDirectory hq).width.comp hs)).add (hw.mod w))

end RelativizedClasses
