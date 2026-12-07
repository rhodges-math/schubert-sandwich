import SchubertSandwich.AlgebraicAlgorithms.Algebra.FirstPassingSchedule
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # The first passing flag has a compact connection description -/

namespace RelativizedClasses

open Complexity

private theorem prefixFlagRouter {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryRouter (fun shape _ wire => prefixFlagRoute (q shape) wire) := by
  intro shape layer wire hf _ hw
  let n := (DirectoryNat.twoPow hq).comp hf
  let i := hw.div n
  let j := hw.mod n
  exact .branch (j.lt i) (.copy j) (DirectoryGate.constant false)

private theorem firstPassingTailDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryRouter (fun shape layer wire => firstPassingTailGate (q shape) layer wire) := by
  intro shape layer wire hf hl hw
  let n := (DirectoryNat.twoPow hq).comp hf
  let two := (DirectoryNat.constant 2).mul n
  let inside := hw.lt n
  exact .branch (hl.eq (DirectoryNat.constant 0))
    (.branch inside (.neg (hw.mul n))
      (.branch (hw.lt two) (.copy ((n.mul n).add (hw.sub n))) (DirectoryGate.constant false)))
    (.branch inside (.conj hw (n.add hw)) (DirectoryGate.constant false))

/-- The first passing bank's dimensions and addressed operands are computable
without writing the full candidate table. -/
theorem firstPassingDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun shape => firstPassingSchedule (q shape)) := by
  let n := DirectoryNat.twoPow hq
  let bank := (balancedDisjunctionDirectory hq).replicate n
  have stage := (LayerDirectory.source n).routeCarryAlong bank n
    (core := fun shape => prefixFlagRoute (q shape))
    (hold := fun _ => AddressedGate.copy) (prefixFlagRouter hq)
    (fun _ _ hw => DirectoryGate.copy hw)
  exact stage.append (DirectoryNat.constant 2) n
    (fun shape => (Nat.le_add_left (2 ^ q shape) (2 ^ q shape * 2 ^ q shape)).trans
      (le_max_right _ _))
    (firstPassingTailDirectory hq)

end RelativizedClasses
