import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.DeterminantSize
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Route a compact Gram matrix to the identity-padded determinant grid -/

namespace RelativizedClasses

open Complexity

/-- The given square occupies the leading cell block. Unused diagonal cells
have constant coefficient one, and all other padding is zero. -/
def gradientGramGridGate (q rows cell bit : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let P := N * N
  let i := cell / N
  let j := cell % N
  if bit < P then
    if i < rows ∧ j < rows then .copy ((i * rows + j) * P + bit)
    else .constant (decide (i = j ∧ bit = 0))
  else .constant false

/-- Decode the cell and its local bit from a grid register address. -/
def gradientGramGridRoute (q rows wire : ℕ) : AddressedGate :=
  let W := (integerPolynomialGrid q).width
  gradientGramGridGate q rows (wire / W) (wire % W)

private theorem gradientGramGridRoute_directory {q rows : List Bool → ℕ}
    (hq : UnaryFn q) (hr : DirectoryNat rows) :
    DirectoryRouter (fun x _ wire => gradientGramGridRoute (q x) (rows x) wire) := by
  intro shape layer wire hs _ hi
  let N := DirectoryNat.twoPow (hq.comp hs)
  let P := N.mul N
  let dim := hr.comp hs
  let W := (integerPolynomialGridDirectory hq).width.comp hs
  let cell := hi.div W
  let bit := hi.mod W
  let i := cell.div N
  let j := cell.mod N
  let entry := (i.mul dim).add j
  exact .branch (bit.lt P)
    (.branch ((i.lt dim).and (j.lt dim)) (.copy ((entry.mul P).add bit))
      (.test ((i.eq j).and (bit.eq (DirectoryNat.constant 0))))) (.constant false)

/-- The determinant retains the specified contiguous suffix after its circuit registers. -/
abbrev gradientGramDeterminant (source : LayerSchedule)
    (q rows count width sideBase extra : ℕ) : LayerSchedule :=
  let D := polynomialDeterminantSchedule q rows count width
  source.routeInto (D.carryAlong extra)
    (D.carryRoute (gradientGramGridRoute q rows) (fun i => .copy (sideBase + i)))

/-- The determinant's coefficient bank and the saved suffix have compact address maps. -/
theorem gradientGramDeterminant_directory {source : List Bool → LayerSchedule}
    (hS : LayerDirectory source) {q rows count width sideBase extra : List Bool → ℕ}
    (hq : UnaryFn q) (hr : DirectoryNat rows) (hc : DirectoryNat count)
    (hw : DirectoryNat width) (hs : DirectoryNat sideBase) (he : DirectoryNat extra) :
    LayerDirectory (fun x => gradientGramDeterminant (source x) (q x) (rows x) (count x)
      (width x) (sideBase x) (extra x)) := by
  apply hS.routeCarryAlong (polynomialDeterminantDirectory hq hr hc hw) he
    (gradientGramGridRoute_directory hq hr)
  intro shape layer wire hshape _ hwire
  exact .copy ((hs.comp hshape).add hwire)

/-- The saved suffix is available at the determinant circuit's width. -/
theorem gradientGramDeterminant_saved (source : LayerSchedule)
    (q rows count width sideBase extra : ℕ) (input : Fin source.literalCount → Bool)
      (i : Fin extra) :
    let S := gradientGramDeterminant source q rows count width sideBase extra
    let D := polynomialDeterminantSchedule q rows count width
    S.contents input S.depth (D.width + i.val) =
      source.contents input source.depth (sideBase + i.val) := by
  intro S D
  let hold (k : ℕ) := AddressedGate.copy (sideBase + k)
  let route := D.carryRoute (gradientGramGridRoute q rows) hold
  change (source.routeInto (D.carryAlong extra) route).contents input
    (source.routeInto (D.carryAlong extra) route).depth (D.width + i.val) = _
  rw [LayerSchedule.routeCarryAlong_contents, LayerSchedule.carryAlong_retained _ _ _ le_rfl]
  all_goals rfl

end RelativizedClasses
