import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchAddress
import SchubertSandwich.AlgebraicAlgorithms.Algebra.UnaryExponentDirectory

/-! # Compact binary descriptions of the site-ordinal decoder -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Every proposed preprocessing tag can be given to the prepared-row producer. -/
structure SturmSiteTagDirectory (tag : List Bool → SymbolicSturmRow.TarskiTags) : Prop where
  root : DirectoryNat (fun x => (tag x).rootDegree)
  derivative : DirectoryNat (fun x => (tag x).derivativeDegree)
  repeated : DirectoryNat (fun x => (tag x).repeatedDegree)
  squarefree : DirectoryNat (fun x => (tag x).squarefreeDegree)
  test : DirectoryNat (fun x => (tag x).testDegree)
  common : DirectoryNat (fun x => (tag x).commonDegree)
  first : DirectoryNat (fun x => (tag x).firstDegree)
  dividend : DirectoryNat (fun x => (tag x).dividendDegree)
  dividendZero : FPPred (fun x => (tag x).dividendZero = true)

/-- Each of the five fields decoded from a Sturm projection-site address has a polynomial-time
binary encoding. -/
theorem sturmSiteOrdinalParts_directory {cap address : List Bool → ℕ}
    (hCap : DirectoryNat cap) (hAddress : DirectoryNat address) :
    let parts := fun x => sturmSiteOrdinalParts (cap x) (address x)
    DirectoryNat (fun x => (parts x).1) ∧ DirectoryNat (fun x => (parts x).2.1) ∧
      DirectoryNat (fun x => (parts x).2.2.1) ∧ DirectoryNat (fun x => (parts x).2.2.2.1) ∧
      DirectoryNat (fun x => (parts x).2.2.2.2) := by
  let two := DirectoryNat.constant 2
  let tail := (hCap.powUnary (.const 3)).mul two
  let armStride := (DirectoryNat.constant 13).mul tail
  let tagStride := (hCap.powUnary (.const 2)).mul armStride
  let arm := hAddress.mod tagStride
  let kind := arm.mod armStride
  let pos := kind.mod tail
  exact ⟨hAddress.div tagStride, arm.div armStride, (kind.div tail).mod (.constant 13), pos.div two,
    pos.mod two⟩

/-- A fixed digit of the site address in base `cap` can be read in polynomial time. -/
theorem sturmSiteOrdinalDigit_directory {cap word : List Bool → ℕ}
    (hCap : DirectoryNat cap) (hWord : DirectoryNat word) (length digit : ℕ) :
    DirectoryNat (fun x => sturmSiteOrdinalDigit (cap x) length (word x) digit) :=
  (hWord.div (hCap.powUnary (.const (length - (digit + 1))))).mod hCap

/-- The eight degree tags and dividend test use only binary parts of the site index. -/
theorem sturmSiteOrdinalTags_directory {cap address : List Bool → ℕ}
    (hCap : DirectoryNat cap) (hAddress : DirectoryNat address) :
    SturmSiteTagDirectory (fun x => sturmSiteOrdinalTags (cap x) (address x)) := by
  let hTag := (sturmSiteOrdinalParts_directory hCap hAddress).1
  let hWord := hTag.div (.constant 2)
  let digit := sturmSiteOrdinalDigit_directory hCap hWord 8
  have hZero : FPPred (fun x => (sturmSiteOrdinalTags (cap x) (address x)).dividendZero = true) :=
    ((hTag.mod (.constant 2)).eq (.constant 1)).of_iff (fun x => by simp [sturmSiteOrdinalTags])
  exact ⟨digit 0, digit 1, digit 2, digit 3, digit 4, digit 5, digit 6, digit 7, hZero⟩

/-- Numeric kind selection is compact even with exponentially many site ordinals. -/
theorem sturmSiteOrdinalKind_directory {cap address : List Bool → ℕ}
    (hCap : DirectoryNat cap) (hAddress : DirectoryNat address) :
    DirectoryNat (fun x => (sturmSiteOrdinalKind (cap x) (address x)).val) :=
  (sturmSiteOrdinalParts_directory hCap hAddress).2.2.1

end RelativizedClasses
