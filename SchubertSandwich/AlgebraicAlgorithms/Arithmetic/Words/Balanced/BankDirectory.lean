import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.EncodedProduct

/-! # Compact directories for balanced binary arithmetic banks -/

namespace RelativizedClasses

open Complexity

private theorem siblingRoute_directory {bits count width w : List Bool → ℕ}
    (hb : DirectoryNat bits) (hc : DirectoryNat count) (hwidth : DirectoryNat width)
    (hw : DirectoryNat w) :
    DirectoryGate (fun x => balancedWordRewireGate (bits x) (count x) (width x) (w x)) := by
  let b := hw.div hwidth
  let i := hw.mod hwidth
  let l := (DirectoryNat.constant 2).mul b
  let r := l.add (DirectoryNat.constant 1)
  let d := (DirectoryNat.constant 2).mul hb
  exact .branch (i.lt hb) (.copy (((l.mod hc).mul hwidth).add i))
    (.branch (i.lt d) (.copy (((r.mod hc).mul hwidth).add (i.sub hb))) (DirectoryGate.constant
      false))

/-- A reduction layer reads its phase from the period and its operand addresses
from the two balanced child blocks. -/
theorem LayerDirectory.balancedRouter {s : List Bool → LayerSchedule} (hs : LayerDirectory s)
    {bits blocks : List Bool → ℕ} (hb : DirectoryNat bits) (hc : DirectoryNat blocks) :
    DirectoryRouter (fun shape step wire => balancedWordGate (bits shape) (blocks shape)
      (s shape) step wire) := by
  intro shape layer wire hx hl hw
  let period := (hs.depth.comp hx).add (DirectoryNat.constant 1)
  let offset := hl.mod period
  exact .branch (offset.eq (DirectoryNat.constant 0))
    (siblingRoute_directory (hb.comp hx) (hc.comp hx) (hs.width.comp hx) hw)
    ((hs.replicate hc).router hx (offset.sub (DirectoryNat.constant 1)) hw)

/-- The padded balanced tree is described by the same fixed-size round formula. -/
theorem LayerDirectory.balancedTail {s seed : List Bool → LayerSchedule}
    (hs : LayerDirectory s) (hsd : LayerDirectory seed)
    {bits rounds : List Bool → ℕ} (hb : DirectoryNat bits) (hr : UnaryFn rounds)
    (hresult : ∀ shape, (s shape).resultCount = bits shape)
    (hwidth : ∀ shape, (seed shape).width = 2 ^ rounds shape * (s shape).width) :
    LayerDirectory (fun shape => balancedBitTail (bits shape) (rounds shape) (s shape) (seed shape)
      (hresult shape) (hwidth shape)) := by
  have hbound (shape : List Bool) : bits shape ≤ (seed shape).width := by
    rw [hwidth, ← hresult]
    exact (s shape).resultCount_le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  exact hsd.append ((DirectoryNat.ofUnary hr).mul (hs.depth.add (DirectoryNat.constant 1))) hb
    hbound (hs.balancedRouter hb (DirectoryNat.twoPow hr))

/-- The product of an entire bank has a compact connection description. -/
theorem LayerDirectory.encodedProductBank {s : List Bool → LayerSchedule}
    (hs : LayerDirectory s) {bits rounds : List Bool → ℕ} (hb : DirectoryNat bits)
      (hr : UnaryFn rounds)
    (hresult : ∀ shape, (s shape).resultCount = bits shape) :
    LayerDirectory (fun shape => encodedProductBank (bits shape) (rounds shape) (s shape)
      (hresult shape)) :=
  hs.balancedTail (source ((DirectoryNat.twoPow hr).mul hs.width)) hb hr hresult (fun _ => rfl)

end RelativizedClasses
