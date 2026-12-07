import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.DirectoryRoutes

/-! # Compact directory of the modular adder's final gates -/

namespace RelativizedClasses

open Complexity

private theorem wordXorDirectory {n phase w : List Bool → ℕ}
    {l r : List Bool → ℕ → ℕ} (hn : DirectoryNat n) (hp : DirectoryNat phase) (hw : DirectoryNat w)
    (hl : ∀ {i : List Bool → ℕ}, DirectoryNat i → DirectoryNat (fun x => l x (i x)))
    (hr : ∀ {i : List Bool → ℕ}, DirectoryNat i → DirectoryNat (fun x => r x (i x))) :
    DirectoryGate (fun x => wordXorGate (n x) (l x) (r x) (phase x) (w x)) := by
  let bankSize := ((DirectoryNat.constant 2).mul hn).mul hn
  let bank := hw.div bankSize
  let bit := (hw.mod bankSize).mod hn
  let bank4 := bank.eq (DirectoryNat.constant 4)
  let bank5 := bank.eq (DirectoryNat.constant 5)
  let at5 := hn.carryWire (DirectoryNat.constant 5) (DirectoryNat.constant 0) bit
  refine (DirectoryGate.branch (hp.eq (DirectoryNat.constant 0))
    (.branch bank4 (.disj (hl bit) (hr bit)) (.branch bank5 (.conj (hl bit) (hr bit)) (.copy hw)))
    (.branch (hp.eq (DirectoryNat.constant 1)) (.branch bank5 (.neg hw) (.copy hw))
      (.branch (hp.eq (DirectoryNat.constant 2)) (.branch bank4 (.conj hw at5) (.copy hw))
        (.copy hw)))).equal ?_
  intro x
  unfold wordXorGate carryBankSize
  generalize phase x = k
  rcases k with _ | _ | _ | k <;> rfl

private theorem carrySumDirectory {n phase w : List Bool → ℕ}
    (hn : DirectoryNat n) (hp : DirectoryNat phase) (hw : DirectoryNat w) :
    DirectoryGate (fun x => carrySumGate (n x) (phase x) (w x)) := by
  let at4 {c : List Bool → ℕ} (hc : DirectoryNat c) :=
    hn.carryWire (DirectoryNat.constant 4) (DirectoryNat.constant 0) hc
  let mk1 (j : List Bool → ℕ) (hj : DirectoryNat j) :=
    hn.carryWire (DirectoryNat.constant 1) hj (DirectoryNat.constant 0)
  exact .branch (hp.lt (DirectoryNat.constant 3))
    (wordXorDirectory (l := fun _ => id) (r := fun x i => n x + i) hn hp hw (fun h => h)
      (fun h => hn.add h))
    (.branch (hp.lt (DirectoryNat.constant 6))
      (wordXorDirectory (l := fun x => carryWire (n x) 4 0)
        (r := fun x j => carryWire (n x) 1 j 0) hn (hp.sub (DirectoryNat.constant 3)) hw
        (fun h => at4 h) (fun h => mk1 _ h))
      (.branch (hw.lt hn) (.copy (at4 hw)) (.copy hw)))

/-- The adder directory is polynomial-time on binary shape and wire addresses. -/
theorem carryAdderDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => carryAdderSchedule (q x)) := by
  let h := carryReductionDirectory hq
  let n := DirectoryNat.twoPow hq
  exact h.append (DirectoryNat.constant 7) n
    (fun shape => ((by omega : 2 ^ q shape ≤ 2 * 2 ^ q shape).trans
      (carry_inputs_le_width (Nat.two_pow_pos (q shape)))))
    (fun hf hp hw => carrySumDirectory (n.comp hf) hp hw)

end RelativizedClasses
