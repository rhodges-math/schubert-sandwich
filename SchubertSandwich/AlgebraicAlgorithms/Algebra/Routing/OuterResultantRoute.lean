import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.Bank
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.LinearWords
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.DeterminantRead

/-! # Combining computed gradient equations with the literal linear form -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Load the packed equation coefficient words and the final linear-form block. -/
def outerResultantRoute (q n B count wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let W := N * N
  let spaces := B ^ n
  let block := wire / W
  let p := wire % W / N
  let bit := wire % N
  if block / spaces < n then
    if p < count then .copy ((block * N + p) * (productSchedule q).width + bit)
    else .constant false
  else resultantLinearBankGate q n B B (wire - n * spaces * W)

/-- A wire address determines the polynomial input gate for the outer resultant. -/
theorem outerResultantRoute_directory {q n B count wire : List Bool → ℕ} (hq : UnaryFn q)
    (hn : UnaryFn n) (hB : DirectoryNat B) (hc : DirectoryNat count) (hw : DirectoryNat wire) :
    DirectoryGate (fun x => outerResultantRoute (q x) (n x) (B x) (count x) (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let spaces := hB.powUnary hn
  let block := hw.div W
  let p := (hw.mod W).div N
  let bit := hw.mod N
  let productWidth := (productDirectory hq).width
  let rows := DirectoryNat.ofUnary hn
  exact .branch ((block.div spaces).lt rows)
    (.branch (p.lt hc) (.copy ((((block.mul N).add p).mul productWidth).add bit)) (.constant false))
    (resultantLinearBankGate_directory hq hn hB hB (hw.sub ((rows.mul spaces).mul W)))

/-- The determinant gets its coefficients from the outer pencil and the fixed linear-form
literals. -/
noncomputable abbrev outerResultantSchedule (S : LayerSchedule) (q n B d count width : ℕ)
    : LayerSchedule :=
  S.routeInto (resultantDeterminantSchedule q n B d count width) (outerResultantRoute q n B count)

/-- The outer resultant schedule has a directory from its source and resource parameters. -/
theorem outerResultantDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q n B d count width : List Bool → ℕ} (hq : UnaryFn q) (hn : UnaryFn n)
    (hB : DirectoryNat B) (hd : DirectoryNat d) (hc : DirectoryNat count) (hWidth : DirectoryNat
      width) :
    LayerDirectory (fun x => outerResultantSchedule (S x) (q x) (n x) (B x) (d x) (count x)
      (width x)) := by
  apply hS.routeInto (resultantDeterminantDirectory hq hn hB hd hc hWidth)
  intro shape layer wire hx _ hi
  exact outerResultantRoute_directory (hq.comp hx) (hn.comp hx) (hB.comp hx) (hc.comp hx) hi

end RelativizedClasses
