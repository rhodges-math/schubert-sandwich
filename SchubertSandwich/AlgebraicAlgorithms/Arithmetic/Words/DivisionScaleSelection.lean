import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.Disjunction
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.CarriedRegisters
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.Packing
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ModularWordBits
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.DivisionBounds
import Mathlib.Data.Nat.Bitwise

/-! # One-hot selection of the geometric divider's scale -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The bit at j is set and there is no later set bit. -/
def highestSetBit {n : ℕ} (input : Fin n → Bool) (j : Fin n) : Bool :=
  input j && !(decide (∃ i : Fin n, j.val < i.val ∧ input i = true))

private theorem divisorInputBit {q : ℕ} (a b : Word q) (i : Fin (2 ^ q)) :
    carryInputs (modularBit a) (modularBit b) ⟨2 ^ q + i.val, by have h := i.isLt; omega⟩ =
      modularBit b i := by
  unfold carryInputs
  rw [dite_eq_right (by omega : ¬ 2 ^ q + i.val < 2 ^ q)]
  congr 1
  apply Fin.ext
  exact Nat.add_sub_cancel_left _ _

private def higherDivisorBitGate (q j wire : ℕ) : AddressedGate :=
  if j < wire then .copy (2 ^ q + wire) else .constant false

private abbrev higherDivisorBitFrame (q j : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let T := balancedDisjunction q
  (bitSource (2 * n)).routeInto (T.carryAlong (2 * n))
    (T.carryRoute (higherDivisorBitGate q j) AddressedGate.copy)

private theorem higherDivisorBitFrame_contents {q : ℕ} (j : ℕ) (a b : Word q) :
    let n := 2 ^ q
    let S := higherDivisorBitFrame q j
    let args := carryInputs (modularBit a) (modularBit b)
    S.contents args S.depth 0 =
      decide (∃ i : Fin n, j < i.val ∧ modularBit b i = true) ∧
    ∀ i : Fin (2 * n), S.contents args S.depth (n + i.val) = args i := by
  let n := 2 ^ q
  let B := bitSource (2 * n)
  let T := balancedDisjunction q
  let S := higherDivisorBitFrame q j
  let args := carryInputs (modularBit a) (modularBit b)
  let next : Fin n → Bool := fun i => if j < i.val then modularBit b i else false
  have hc : (fun i : Fin n => (higherDivisorBitGate q j i.val).eval
      (B.contents args B.depth)) = next := by
    funext i
    by_cases hi : j < i.val
    · unfold higherDivisorBitGate
      rw [ite_eq_left hi, AddressedGate.eval]
      have haddr : n + i.val < 2 * n := by have := i.isLt; omega
      rw [show B.contents args B.depth (n + i.val) = args ⟨n + i.val, haddr⟩ from
        bitSource_contents args ⟨n + i.val, haddr⟩]
      change carryInputs (modularBit a) (modularBit b) ⟨n + i.val, haddr⟩ = next i
      simpa only [next, hi, ite_true] using divisorInputBit a b i
    · simp only [higherDivisorBitGate, next, hi, ite_false, AddressedGate.eval]
  have hh : (fun i : Fin (2 * n) => (AddressedGate.copy i.val).eval (B.contents args B.depth)) =
      args := funext (bitSource_contents args)
  have h := B.routeCarryAlong_contents T (2 * n) (higherDivisorBitGate q j) AddressedGate.copy args
  rw [hc, hh] at h
  change S.contents args S.depth 0 = _ ∧ _
  rw [h]
  constructor
  · have hn : 0 < n := Nat.two_pow_pos q
    rw [T.carryAlong_core _ _ hn]
    change T.contents next T.depth ((0 : Fin 1).val) = _
    rw [← T.eval_eq_contents next (0 : Fin 1), balancedDisjunction_eval]
    have he (i : Fin n) : next i = true ↔ j < i.val ∧ modularBit b i = true := by
      by_cases h : j < i.val <;> simp [next, h]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, he]
  · intro i
    exact T.carryAlong_retained _ _ le_rfl i

private def divisionScalePreparationGate (q j wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  if wire < 2 * n then .copy (n + wire)
  else if wire = 2 * n then .copy (n + (n + j))
  else .neg 0

/-- Save the operands followed by two bits whose conjunction selects the scale. -/
abbrev divisionScalePreparationFrame (q j : ℕ) : LayerSchedule :=
  (higherDivisorBitFrame q j).routeInto (bitSource (2 * 2 ^ q + 2)) (divisionScalePreparationGate
    q j)

/-- The scale preparation stores the original input, the named divisor bit,
and whether all higher divisor bits vanish. -/
theorem divisionScalePreparationFrame_contents {q : ℕ} (j : Fin (2 ^ q)) (a b : Word q) :
    let n := 2 ^ q
    let S := divisionScalePreparationFrame q j.val
    let args := carryInputs (modularBit a) (modularBit b)
    (∀ i : Fin (2 * n), S.contents args S.depth i.val = args i) ∧
      S.contents args S.depth (2 * n) = modularBit b j ∧
      S.contents args S.depth (2 * n + 1) =
        !(decide (∃ i : Fin n, j.val < i.val ∧ modularBit b i = true)) := by
  let n := 2 ^ q
  let S := divisionScalePreparationFrame q j.val
  let args := carryInputs (modularBit a) (modularBit b)
  obtain ⟨hhigh, hargs⟩ := higherDivisorBitFrame_contents j.val a b
  change (∀ i : Fin (2 * n), S.contents args S.depth i.val = _) ∧
      S.contents args S.depth (2 * n) = _ ∧ S.contents args S.depth (2 * n + 1) = _
  rw [LayerSchedule.routeInto_contents]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    let k : Fin (2 * n + 2) := ⟨i.val, i.isLt.trans_le (by omega)⟩
    change (bitSource (2 * n + 2)).contents _ 0 k.val = _
    rw [bitSource_contents]
    change (divisionScalePreparationGate q j.val i.val).eval _ = args i
    unfold divisionScalePreparationGate
    rw [ite_eq_left (show i.val < 2 * 2 ^ q from i.isLt), AddressedGate.eval]
    exact hargs i
  · let k : Fin (2 * n + 2) := ⟨2 * n, by omega⟩
    change (bitSource (2 * n + 2)).contents _ 0 k.val = _
    rw [bitSource_contents]
    simp only [divisionScalePreparationGate, k, n, lt_irrefl, ite_false, ite_true,
      AddressedGate.eval]
    have haddr : n + j.val < 2 * n := by have := j.isLt; omega
    rw [hargs ⟨n + j.val, haddr⟩]
    exact divisorInputBit a b j
  · let k : Fin (2 * n + 2) := ⟨2 * n + 1, by omega⟩
    change (bitSource (2 * n + 2)).contents _ 0 k.val = _
    rw [bitSource_contents]
    simp only [divisionScalePreparationGate, k, n, Nat.not_succ_lt_self, ite_false,
      Nat.succ_ne_self, AddressedGate.eval]
    rw [hhigh]

/-- A positive divisor that fits the bank selects exactly its highest set bit. -/
theorem highestSetBit_eq_decide {q : ℕ} (b : ℤ) (hb : 0 < b) (hwidth : b.natAbs < 2 ^ (2 ^ q))
    (hn : b.natAbs.log2 < 2 ^ q) (j : Fin (2 ^ q)) :
    highestSetBit (modularBit (b : Word q)) j = decide (j.val = b.natAbs.log2) := by
  have hnat : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb.le
  have hword : (b : Word q) = (b.natAbs : Word q) := by
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using
      (congrArg (Int.castRingHom (Word q)) hnat).symm
  have hbit (i : Fin (2 ^ q)) : modularBit (b : Word q) i = b.natAbs.testBit i.val := by
    let _ : NeZero (2 ^ (2 ^ q) : ℕ) := ⟨by positivity⟩
    rw [hword, modularBit, ZMod.val_natCast, Nat.mod_eq_of_lt hwidth]
  have hset : b.natAbs.testBit b.natAbs.log2 = true :=
    Nat.testBit_log2 (Int.natAbs_ne_zero.mpr hb.ne')
  have hzero {i : ℕ} (hi : b.natAbs.log2 < i) : b.natAbs.testBit i = false :=
    Nat.testBit_eq_false_of_lt ((Nat.lt_log2_self (n := b.natAbs)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hi)))
  apply Bool.eq_iff_iff.mpr
  simp only [highestSetBit, hbit, Bool.and_eq_true, not_decide_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hj, htop⟩
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact htop ⟨⟨b.natAbs.log2, hn⟩, hlt, hset⟩
    · rw [hzero hgt] at hj
      contradiction
  · intro he
    exact ⟨he.symm ▸ hset, fun ⟨i, hi, ht⟩ => by rw [he] at hi; rw [hzero hi] at ht; contradiction⟩

open Complexity

private theorem higherDivisorBitDirectory {q j : List Bool → ℕ} (hq : UnaryFn q)
    (hj : DirectoryNat j) :
    LayerDirectory (fun x => higherDivisorBitFrame (q x) (j x)) := by
  let n := DirectoryNat.twoPow hq
  let both := (DirectoryNat.constant 2).mul n
  apply (LayerDirectory.source both).routeCarryAlong (balancedDisjunctionDirectory hq) both
  · intro shape layer wire hs _ hw
    exact .branch ((hj.comp hs).lt hw) (.copy ((n.comp hs).add hw)) (DirectoryGate.constant false)
  · intro shape layer wire hs _ hw
    exact .copy hw

/-- The scale preparation circuit has a directory from the word exponent and the selected scale
index. -/
theorem divisionScalePreparationDirectory {q j : List Bool → ℕ}
    (hq : UnaryFn q) (hj : DirectoryNat j) :
    LayerDirectory (fun x => divisionScalePreparationFrame (q x) (j x)) := by
  let n := DirectoryNat.twoPow hq
  let both := (DirectoryNat.constant 2).mul n
  apply (higherDivisorBitDirectory hq hj).routeInto (LayerDirectory.source (both.add
    (DirectoryNat.constant 2)))
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let b := both.comp hs
  exact .branch (hw.lt b) (.copy (w.add hw))
    (.branch (hw.eq b) (.copy (w.add (w.add (hj.comp hs)))) (.neg (DirectoryNat.constant 0)))

end RelativizedClasses
