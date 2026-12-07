import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.AdderTail

/-! # Compact operand descriptions for the simultaneous carry circuit -/

namespace RelativizedClasses

open Complexity

/-- Carry addresses are computed by fixed binary arithmetic. -/
theorem DirectoryNat.carryWire {n b r c : List Bool → ℕ}
    (hn : DirectoryNat n) (hb : DirectoryNat b) (hr : DirectoryNat r) (hc : DirectoryNat c) :
    DirectoryNat (fun x => carryWire (n x) (b x) (r x) (c x)) :=
  ((hb.mul (((DirectoryNat.constant 2).mul hn).mul hn)).add (hr.mul hn)).add hc

private theorem carryLoadDirectory {n w : List Bool → ℕ}
    (hn : DirectoryNat n) (hw : DirectoryNat w) :
    DirectoryGate (fun x => carryLoadGate (n x) (w x)) := by
  let bankSize := ((DirectoryNat.constant 2).mul hn).mul hn
  let bank := hw.div bankSize
  let offset := hw.mod bankSize
  let cutoff := offset.div hn
  let bit := offset.mod hn
  let other := hn.add bit
  let inHead := bit.lt cutoff
  refine (DirectoryGate.branch (bank.eq (DirectoryNat.constant 0)) (.copy hw)
    (.branch (bank.eq (DirectoryNat.constant 1))
      (.branch inHead (.conj bit other) (DirectoryGate.constant false))
      (.branch (bank.eq (DirectoryNat.constant 2))
        (.branch inHead (.disj bit other) (DirectoryGate.constant true))
        (DirectoryGate.constant false)))).equal ?_
  intro x
  unfold carryLoadGate carryBankSize
  generalize w x / (2 * n x * n x) = k
  rcases k with _ | _ | _ | k <;> rfl

private theorem carryProductFirstDirectory {n w : List Bool → ℕ}
    (hn : DirectoryNat n) (hw : DirectoryNat w) :
    DirectoryGate (fun x => carryProductFirstGate (n x) (w x)) := by
  let bankSize := ((DirectoryNat.constant 2).mul hn).mul hn
  let bank := hw.div bankSize
  let offset := hw.mod bankSize
  let cutoff := offset.div hn
  let bit := offset.mod hn
  let lo := (DirectoryNat.constant 2).mul bit
  let hi := lo.add (DirectoryNat.constant 1)
  let at1 {c : List Bool → ℕ} (hc : DirectoryNat c) := hn.carryWire (DirectoryNat.constant
    1) cutoff hc
  let at2 {c : List Bool → ℕ} (hc : DirectoryNat c) := hn.carryWire (DirectoryNat.constant
    2) cutoff hc
  refine (DirectoryGate.branch (bank.eq (DirectoryNat.constant 0)) (.copy hw)
    (.branch (bank.eq (DirectoryNat.constant 1)) (.copy (at1 hi))
      (.branch (bank.eq (DirectoryNat.constant 2)) (.conj (at2 hi) (at2 lo))
        (.branch (bank.eq (DirectoryNat.constant 3)) (.conj (at2 hi) (at1 lo))
          (DirectoryGate.constant false))))).equal ?_
  intro x
  unfold carryProductFirstGate carryBankSize
  generalize w x / (2 * n x * n x) = k
  rcases k with _ | _ | _ | _ | k <;> rfl

private theorem carryProductSecondDirectory {n w : List Bool → ℕ}
    (hn : DirectoryNat n) (hw : DirectoryNat w) :
    DirectoryGate (fun x => carryProductSecondGate (n x) (w x)) := by
  let bankSize := ((DirectoryNat.constant 2).mul hn).mul hn
  let bank := hw.div bankSize
  let offset := hw.mod bankSize
  let cutoff := offset.div hn
  let bit := offset.mod hn
  let at3 := hn.carryWire (DirectoryNat.constant 3) cutoff bit
  refine (DirectoryGate.branch (bank.eq (DirectoryNat.constant 0)) (.copy hw)
    (.branch (bank.eq (DirectoryNat.constant 1)) (.disj hw at3)
      (.branch (bank.eq (DirectoryNat.constant 2)) (.copy hw) (DirectoryGate.constant
        false)))).equal ?_
  intro x
  unfold carryProductSecondGate carryBankSize
  generalize w x / (2 * n x * n x) = k
  rcases k with _ | _ | _ | k <;> rfl

/-- Every carry-product layer reads a fixed set of compact operand addresses. -/
theorem carryReductionDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => carryReductionSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let qb := DirectoryNat.ofUnary hq
  let W := (DirectoryNat.constant 7).mul (((DirectoryNat.constant 2).mul n).mul n)
  refine ⟨(DirectoryNat.constant 2).mul n, W,
    ((DirectoryNat.constant 2).mul qb).add (DirectoryNat.constant 1), W, ?_⟩
  intro shape layer wire hf hl hw
  let width := n.comp hf
  let first := hl.eq (DirectoryNat.constant 0)
  let parity := (hl.mod (DirectoryNat.constant 2)).eq (DirectoryNat.constant 1)
  exact .branch first (carryLoadDirectory width hw)
    (.branch parity (carryProductFirstDirectory width hw) (carryProductSecondDirectory width hw))

end RelativizedClasses
