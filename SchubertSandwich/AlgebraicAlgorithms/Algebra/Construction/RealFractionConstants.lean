import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.FractionContour
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionRecords
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.BitTests

/-! # Compact constants for Neff's rational geometric grid -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- The real numerator and the denominator have separate addressed words. -/
def realFractionConstantBit (q numerator denominator wire : ℕ) : Bool :=
  let n := 2 ^ q
  let j := wire / n
  let i := wire % n
  if j = 0 then numerator.testBit i else if j = 2 then denominator.testBit i else false

/-- Generate a real rational constant without input literals. -/
abbrev realFractionConstantSchedule (q numerator denominator : ℕ) : LayerSchedule :=
  (bitSource 0).routeInto (bitSource (F q))
    (fun i => .constant (realFractionConstantBit q numerator denominator i))

private theorem realFractionConstantBit_eq {q numerator denominator : ℕ} (h : 0 < denominator)
    (i : Fin (F q)) :
    realFractionConstantBit q numerator denominator i.val =
      gaussianFractionRecordBits (GaussianFraction.realQuotient (numerator : ℤ) denominator
        h) i := by
  obtain ⟨row, bit, he⟩ := exists_block_address i
  have hj : i = ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩ := Fin.ext he
  rw [hj, gaussianFractionRecordBits_at]
  simp only [realFractionConstantBit, block_address_div row bit, block_address_mod row bit]
  fin_cases row
  · change numerator.testBit bit.val = modularBit (↑(numerator : ℤ) : Word q) bit
    rw [Int.cast_natCast, modularBit_natCast]
  · change false = modularBit (↑(0 : ℤ) : Word q) bit
    rw [Int.cast_zero]
    simp [modularBit]
  · change denominator.testBit bit.val = modularBit (↑(denominator : ℤ) : Word q) bit
    rw [Int.cast_natCast, modularBit_natCast]

/-- The generated constant has exactly the expected Gaussian fraction record. -/
theorem realFractionConstantSchedule_eval {q numerator denominator : ℕ} (h : 0 < denominator)
    (input : Fin 0 → Bool) (i : Fin (F q)) :
    (realFractionConstantSchedule q numerator denominator).circuit.eval input i =
      gaussianFractionRecordBits (GaussianFraction.realQuotient (numerator : ℤ) denominator
        h) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    AddressedGate.eval]
  exact realFractionConstantBit_eq h i

/-- A compact numerator and denominator give a compact circuit descriptor. -/
theorem realFractionConstantDirectory {q numerator denominator : List Bool → ℕ}
    (hq : UnaryFn q) (ha : DirectoryNat numerator) (hb : DirectoryNat denominator) :
    LayerDirectory (fun x => realFractionConstantSchedule (q x) (numerator x) (denominator x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  apply (LayerDirectory.source (c 0)).routeInto (LayerDirectory.source ((c 3).mul n))
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let j := hw.div w
  let i := hw.mod w
  let pos := DirectoryGate.branch (j.eq (c 0)) (.test ((ha.comp hs).testBit i))
    (.branch (j.eq (c 2)) (.test ((hb.comp hs).testBit i)) (DirectoryGate.constant false))
  apply pos.equal
  intro x
  dsimp only [realFractionConstantBit]
  split <;> try rfl
  split <;> rfl

/-- The reciprocal of 2^precision writes just the denominator bit at that address. -/
theorem realDyadicUnitDirectory {q precision : List Bool → ℕ} (hq : UnaryFn q) (hp : DirectoryNat
    precision) :
    LayerDirectory (fun x => realFractionConstantSchedule (q x) 1 (2 ^ precision x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  apply (LayerDirectory.source (c 0)).routeInto (LayerDirectory.source ((c 3).mul n))
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let j := hw.div w
  let i := hw.mod w
  let p := hp.comp hs
  let pos := DirectoryGate.branch (j.eq (c 0)) (.test (i.eq (c 0)))
    (.branch (j.eq (c 2)) (.test (i.eq p)) (DirectoryGate.constant false))
  apply pos.equal
  intro x
  dsimp only [realFractionConstantBit]
  split
  · rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    congr 1
    exact decide_eq_decide.mpr eq_comm
  · split
    · rw [Nat.testBit_two_pow]
      congr 1
      exact decide_eq_decide.mpr eq_comm
    · rfl

end RelativizedClasses