import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.WordSum
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.BitTests
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Compact directory of the simultaneous powers for the geometric reciprocal -/

namespace RelativizedClasses

open Complexity

private theorem powerSeedDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryRouter (fun shape _ wire => powerSeedGate (q shape) wire) := by
  intro shape layer wire hs _ hw
  let n := (DirectoryNat.twoPow hq).comp hs
  let width := (productDirectory hq).width.comp hs
  let block := hw.div width
  let bit := hw.mod width
  exact .branch (bit.lt n)
    (.branch (block.eq (DirectoryNat.constant 0)) (.test (bit.eq (DirectoryNat.constant 0)))
      (.copy bit))
    (DirectoryGate.constant false)

private theorem powerRewireDirectory {q exponent : List Bool → ℕ}
    (hq : UnaryFn q) (he : DirectoryNat exponent) :
    DirectoryRouter (fun shape round wire => powerRewireGate (q shape) (exponent shape)
      round wire) := by
  intro shape round wire hs hr hw
  let n := (DirectoryNat.twoPow hq).comp hs
  let width := (productDirectory hq).width.comp hs
  let block := hw.div width
  let bit := hw.mod width
  let zero := DirectoryNat.constant 0
  let e := he.comp hs
  have h := DirectoryGate.branch (bit.lt n) (.copy ((block.mul width).add bit))
    (.branch (bit.lt ((DirectoryNat.constant 2).mul n))
      (.branch ((block.eq zero).and (e.testBit hr).not)
        (.test (bit.eq n)) (.copy (width.add (bit.sub n)))) (DirectoryGate.constant false))
  exact h.equal (fun x => by
    have hneg : ((!(exponent (shape x)).testBit (round x)) = true) ↔
        ¬(exponent (shape x)).testBit (round x) = true := by
      cases (exponent (shape x)).testBit (round x) <;> decide
    simp only [powerRewireGate, hneg])

private theorem powerRoundDirectory {q exponent : List Bool → ℕ}
    (hq : UnaryFn q) (he : DirectoryNat exponent) :
    DirectoryRouter (fun shape step wire => powerRoundGate (q shape) (exponent shape) step
      wire) := by
  intro shape layer wire hs hl hw
  let P := productDirectory hq
  let period := (P.depth.comp hs).add (DirectoryNat.constant 1)
  let offset := hl.mod period
  let bank := P.replicate (DirectoryNat.constant 2)
  exact .branch (offset.eq (DirectoryNat.constant 0))
    (powerRewireDirectory hq he hs (hl.div period) hw)
    (bank.router hs (offset.sub (DirectoryNat.constant 1)) hw)

/-- An exponent bank uses compact binary exponent tests and the common product directory. -/
theorem modularPowerDirectory {q exponent rounds : List Bool → ℕ}
    (hq : UnaryFn q) (he : DirectoryNat exponent) (hr : DirectoryNat rounds) :
    LayerDirectory (fun x => powerSchedule (q x) (exponent x) (rounds x)) := by
  let n := DirectoryNat.twoPow hq
  let P := productDirectory hq
  let one := DirectoryNat.constant 1
  refine ⟨n, n, one.add (hr.mul (P.depth.add one)), (DirectoryNat.constant 2).mul P.width, ?_⟩
  intro shape layer wire hs hl hw
  exact .branch (hl.eq (DirectoryNat.constant 0)) (powerSeedDirectory hq hs hl hw)
    (powerRoundDirectory hq he hs (hl.sub one) hw)

/-- Broadcast a word to a parallel bank of all short exponents. -/
theorem powerBankDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => powerBank (q x)) := by
  let n := DirectoryNat.twoPow hq
  let P := modularPowerDirectory hq (DirectoryNat.constant 0) (DirectoryNat.ofUnary hq)
  have B : LayerDirectory (fun x => powerBankFamily (q x)) := by
    apply parallelScheduleFamilyDirectory n P.width P.depth
    intro shape block layer wire hs hb hl hw
    let q' := hq.comp hs
    exact (modularPowerDirectory q' hb (DirectoryNat.ofUnary q')).router id_mem_FP hl hw
  apply (LayerDirectory.source n).routeInto B
  intro shape layer wire hs _ hw
  let k := hw.mod (P.width.comp hs)
  exact .branch (k.lt (n.comp hs)) (.copy k) (DirectoryGate.constant false)

/-- Shift and sum the powers with the prescribed compact term and scale parameters. -/
theorem geometricWordSumDirectory {q scale terms : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat scale) (ht : DirectoryNat terms) :
    LayerDirectory (fun x => geometricWordSumSchedule (q x) (scale x) (terms x)) := by
  apply (powerBankDirectory hq).routeInto (wordSumDirectory hq)
  intro shape layer wire hf _ hw
  let n := (DirectoryNat.twoPow hq).comp hf
  let A := (carryAdderDirectory hq).width.comp hf
  let t := ht.comp hf
  let P := (modularPowerDirectory hq (DirectoryNat.constant 0) (DirectoryNat.ofUnary
    hq)).width.comp hf
  let i := hw.mod A
  let j := hw.div A
  let shift := (hs.comp hf).mul ((t.sub (DirectoryNat.constant 1)).sub j)
  exact .branch ((i.lt n).and ((j.lt t).and (shift.le i)))
    (.copy ((j.mul P).add (i.sub shift))) (DirectoryGate.constant false)

end RelativizedClasses
