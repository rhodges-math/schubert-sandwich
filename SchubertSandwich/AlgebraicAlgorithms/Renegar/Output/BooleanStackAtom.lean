import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Base
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Power
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedNormalized
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.PrefixInstructionReads

/-! # The encoded comparisons at the leaves of a Boolean matrix -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- One atom uses three relation bits followed by the positive and zero bits. -/
def qeBooleanStackAtomGate (layer wire : ℕ) : AddressedGate :=
  if layer = 0 then
    if wire < 18 then
      if (wire / 3).testBit (wire % 3) then .copy (wire % 3) else .neg (wire % 3)
    else if wire = 18 then .neg 3
    else if wire = 19 then .copy 4
    else if wire = 20 then .neg 4
    else if wire = 21 then .disj 3 4
    else if wire = 22 then .copy 3
    else .constant false
  else if layer = 1 then
    if wire < 18 ∧ wire % 3 = 0 then .conj wire (wire + 1)
    else if wire = 23 then .neg 21 else .copy wire
  else if layer = 2 then
    if wire < 6 then .conj (wire * 3) (wire * 3 + 2) else .copy wire
  else if layer = 3 then
    if wire < 6 then .conj wire (if wire = 0 then 23 else 17 + wire) else .constant false
  else if layer = 4 then
    if wire < 3 then .disj (2 * wire) (2 * wire + 1) else .constant false
  else if layer = 5 then
    if wire = 0 then .disj 0 1 else .copy wire
  else .disj 0 2

/-- Evaluate a sign test from its three relation bits and two sign bits. -/
abbrev qeBooleanStackAtomWorker : LayerSchedule where
  width := 24
  depth := 7
  literalCount := 5
  resultCount := 1
  literalCount_le := by decide
  resultCount_le := by decide
  gate := qeBooleanStackAtomGate

/-- Pack an atom's relation tag and the given sign into the circuit's five input bits. -/
def qeBooleanStackAtomBits (test : SignTest) (s : SignType) (wire : Fin 5) : Bool :=
  if h : wire.val < 3 then (signTag test).testBit wire.val
  else recoverySignCode s ⟨wire.val - 3, by have hb := wire.isLt; omega⟩

/-- The atom circuit returns the Boolean value of the sign test. -/
theorem qeBooleanStackAtomWorker_eval (test : SignTest) (s : SignType) :
    qeBooleanStackAtomWorker.circuit.eval (qeBooleanStackAtomBits test s) 0 =
      sampleAtomSignValue test s := by
  cases test <;> cases s <;> decide

/-- Give a fixed directory for the five-input atom circuit. -/
theorem qeBooleanStackAtomWorker_directory : LayerDirectory (fun _ =>
    qeBooleanStackAtomWorker) := by
  let c := DirectoryNat.constant
  refine ⟨c 5, c 1, c 7, c 24, ?_⟩
  intro shape layer wire _ hd hi
  let first := DirectoryGate.branch (hi.lt (c 18))
    (.branch ((hi.div (c 3)).testBit (hi.mod (c 3))) (.copy (hi.mod (c 3))) (.neg (hi.mod (c 3))))
    (.branch (hi.eq (c 18)) (.neg (c 3)) (.branch (hi.eq (c 19)) (.copy (c 4))
      (.branch (hi.eq (c 20)) (.neg (c 4)) (.branch (hi.eq (c 21)) (.disj (c 3) (c 4))
        (.branch (hi.eq (c 22)) (.copy (c 3)) (.constant false))))))
  let second := DirectoryGate.branch ((hi.lt (c 18)).and ((hi.mod (c 3)).eq (c 0)))
    (.conj hi (hi.add (c 1))) (.branch (hi.eq (c 23)) (.neg (c 21)) (.copy hi))
  let third := DirectoryGate.branch (hi.lt (c 6))
    (.conj (hi.mul (c 3)) ((hi.mul (c 3)).add (c 2))) (.copy hi)
  let fourth := DirectoryGate.branch (hi.lt (c 6))
    (.conj hi (DirectoryNat.branch (hi.eq (c 0)) (c 23) ((c 17).add hi))) (.constant false)
  let fifth := DirectoryGate.branch (hi.lt (c 3))
    (.disj ((c 2).mul hi) (((c 2).mul hi).add (c 1))) (.constant false)
  exact .branch (hd.eq (c 0)) first (.branch (hd.eq (c 1)) second (.branch (hd.eq (c 2)) third
    (.branch (hd.eq (c 3)) fourth (.branch (hd.eq (c 4)) fifth
      (.branch (hd.eq (c 5)) (.branch (hi.eq (c 0)) (.disj (c 0) (c 1)) (.copy hi))
        (.disj (c 0) (c 2)))))))

end RelativizedClasses
