import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Circuit
import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds

/-! # Compact addresses and resource bounds for the physical quantifier fold -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The two-layer flag preparation schedule is polynomial-time addressable from the row exponent. -/
theorem chartTruthFoldPrepareDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => chartTruthFoldPrepare (q x)) := by
  let n := DirectoryNat.twoPow hq
  let width := (DirectoryNat.constant 3).mul n
  refine ⟨width, n, DirectoryNat.constant 2, width, ?_⟩
  intro shape layer wire hs hl hw
  let N := n.comp hs
  let count := (DirectoryNat.constant 2).mul N
  exact .branch (hw.lt N)
    (.branch (hl.eq (.constant 0)) (.conj hw (N.add hw)) (.conj hw (count.add hw))) (.copy hw)

private theorem chartTruthFoldWorkerDirectory {q : List Bool → ℕ} (hq : UnaryFn q)
    {universal : List Bool → Bool} (hu : FPPred (fun x => universal x = true)) :
    LayerDirectory (fun x => chartTruthFoldWorker (q x) (universal x)) := by
  let R := (chartTruthFoldPrepareDirectory hq).routeInto (balancedDisjunctionDirectory hq)
    (route := fun _ => AddressedGate.copy) (fun _ _ h => DirectoryGate.copy h)
  exact R.routeInto (LayerDirectory.source (DirectoryNat.constant 1))
    (route := fun x => chartTruthFoldFinalRoute (universal x)) (fun hs _ _ =>
      .branch (hu.comp hs) (.neg (.constant 0)) (.copy (.constant 0)))

/-- The route loading chart rows, denominator bits and truth bits is polynomial-time computable. -/
theorem chartTruthFoldInputRouter {q slots rows stride denominator truths : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat slots) (hr : DirectoryNat rows)
    (hw : DirectoryNat stride) (hd : DirectoryNat denominator) (ht : DirectoryNat truths)
    {universal : List Bool → Bool} (hu : FPPred (fun x => universal x = true)) :
    DirectoryRouter (fun shape _ wire => chartTruthFoldInputRoute (q shape) (slots shape)
      (rows shape)
      (stride shape) (denominator shape) (truths shape) (universal shape) wire) := by
  intro shape layer wire hf _ hi
  let N := (DirectoryNat.twoPow hq).comp hf
  let row := hi.mod N
  let bank := hi.div N
  let start := (hr.comp hf).add (row.mul (hw.comp hf))
  let test := start.add (hd.comp hf)
  let truth := (ht.comp hf).add row
  exact .branch (row.lt (hs.comp hf))
    (.branch (bank.eq (.constant 0)) (.copy start)
      (.branch (bank.eq (.constant 1)) (.neg test)
        (.branch (bank.eq (.constant 2)) (.branch (hu.comp hf) (.neg truth) (.copy truth))
          (DirectoryGate.constant false))))
    (DirectoryGate.constant false)

/-- Each operand, including the masked padding circuits, has a compact directory. -/
theorem chartTruthFoldCircuit_directory {source : List Bool → LayerSchedule} (hSource
    : LayerDirectory source)
    {q slots rows stride denominator truths : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat slots) (hr : DirectoryNat rows)
    (hw : DirectoryNat stride) (hd : DirectoryNat denominator) (ht : DirectoryNat truths)
    {universal : List Bool → Bool} (hu : FPPred (fun x => universal x = true)) :
    LayerDirectory (fun x => chartTruthFoldCircuit (source x) (q x) (slots x) (rows x)
      (stride x) (denominator x) (truths x) (universal x)) :=
  hSource.routeCarryAlong (chartTruthFoldWorkerDirectory hq hu) hSource.width
    (chartTruthFoldInputRouter hq hs hr hw hd ht hu) (fun _ _ hi => DirectoryGate.copy hi)

end RelativizedClasses
